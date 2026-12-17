import PrimonParity.Reentrance

/-!
# No finite upper bound on the number of reversals

Arbitrarily many disjoint sign-changing intervals can be prescribed
near the boundary, even with finitely many distinct ordinary primes
and with any fixed initial inclusion and exclusion pattern.
-/

noncomputable section
open Set Filter Topology
namespace PrimonParity

/-- Opposite strict signs and a zero in each of n disjoint intervals. -/
def AtLeastReversals (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :=
  ∃ l r : Fin n → ℝ, (∀ i, 1 < l i ∧ l i < r i ∧ r i < a ∧
    0 < f (l i) ∧ f (r i) < 0 ∧ ∃ t ∈ Ioo (l i) (r i), f t = 0) ∧
    ∀ i j, i < j → r j < l i

theorem ReentersAtOne.intervals {f : ℝ → ℝ} (h : ReentersAtOne f) {a : ℝ} (ha : 1 < a) :
    ∃ l r : ℕ → ℝ, (∀ i, 1 < l i ∧ l i < r i ∧ r i < a ∧ 0 < f (l i) ∧ f (r i) < 0) ∧
      ∀ i j, i < j → r j < l i := by
  choose u v e using fun x : Ioi (1:ℝ) => h x x.property
  let cut : ℕ → Ioi (1:ℝ) := Nat.rec ⟨a,ha⟩ (fun _ z => ⟨u z,(e z).1⟩)
  have d : Antitone cut := antitone_nat_of_succ_le fun i =>
    (show u (cut i) ≤ (cut i).val from ((e _).2.1.trans (e _).2.2.1).le)
  refine ⟨fun i => u (cut i),fun i => v (cut i),fun i => ?_,fun i j hij => ?_⟩
  · obtain ⟨p,q,r,t,w⟩ := e (cut i)
    exact ⟨p,q,r.trans_le (d (Nat.zero_le i)),t,w⟩
  · exact (e (cut j)).2.2.1.trans_le (d (Nat.succ_le_of_lt hij))

theorem ReentersAtOne.infinite_zeros {f : ℝ → ℝ} (h : ReentersAtOne f)
    (c : ContinuousOn f (Ioi 1)) {a : ℝ} (ha : 1 < a) :
    {b ∈ Ioo (1:ℝ) a | f b = 0}.Infinite := by
  obtain ⟨l,r,g,d⟩ := h.intervals ha
  have z (i) : ∃ t ∈ Ioo (l i) (r i), f t = 0 :=
    intermediate_value_Ioo' (g i).2.1.le (c.mono fun _ ht => (g i).1.trans_le ht.1)
      ⟨(g i).2.2.2.2,(g i).2.2.2.1⟩
  choose t ht he using z
  have hm : StrictAnti t := fun i j hij => (ht j).2.trans ((d i j hij).trans (ht i).1)
  apply (infinite_range_of_injective hm.injective).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨(g i).1.trans (ht i).1,(ht i).2.trans (g i).2.2.1⟩,he i⟩

namespace Selection

def take (s : Mask) (k : ℕ) := (Finset.range k).filter fun i => s i = true

theorem bits_take {s : Mask} {k i : ℕ} (hi : i < k) : bits (take s k) i = s i := by
  simp [bits,take,hi]

theorem limit_take (s : Mask) : Tendsto (fun k => bits (take s k)) atTop (𝓝 s) :=
  bits_tendsto fun _ _ h => bits_take h

private theorem finite_signs {s : Mask} (d : twoSided s) (h : ReentersAtOne (testValue s))
    (n : ℕ) {a : ℝ} (ha : 1 < a) : ∀ᶠ k in atTop,
      (take s k).Nonempty ∧ ∀ σ, AtLeastReversals (deltaC (sectors (gas (bits (take s k))).Z σ)) n a := by
  obtain ⟨l,r,g,sep⟩ := h.intervals ha
  obtain ⟨j,hj⟩ := d.1.nonempty
  have both : ∀ᶠ k in atTop, ∀ i : Fin n, 0 < testValue (bits (take s k)) (l i) ∧
      testValue (bits (take s k)) (r i) < 0 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨hl,hr,_,p,q⟩ := g i
    exact ((((continuous_test hl).tendsto s).comp (limit_take s)).eventually (lt_mem_nhds p)).and
      ((((continuous_test (hl.trans hr)).tendsto s).comp (limit_take s)).eventually (gt_mem_nhds q))
  filter_upwards [both,eventually_gt_atTop j] with k hk hjk
  have hF : (take s k).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk,hj⟩⟩
  let _ := bits_nonempty hF
  refine ⟨hF,fun σ => ⟨fun i => l i,fun i => r i,fun i => ?_,fun i j => sep i j⟩⟩
  have hl := (g i).1
  have hr := (g i).2.1
  have p : 0 < deltaC (sectors (gas (bits (take s k))).Z σ) (l i) := by
    rw [← sign_eq_one_iff,gas_sign _ hl,sign_eq_one_iff]
    exact (hk i).1
  have q : deltaC (sectors (gas (bits (take s k))).Z σ) (r i) < 0 := by
    rw [← sign_eq_neg_one_iff,gas_sign _ (hl.trans hr),sign_eq_neg_one_iff]
    exact (hk i).2
  exact ⟨hl,hr,(g i).2.2.1,p,q, intermediate_value_Ioo' hr.le
    (((gas (bits (take s k))).continuous_deltaC σ).mono fun _ ht => hl.trans_le ht.1) ⟨q,p⟩⟩

theorem match_initial (s : Mask) (k : ℕ) :
    ∃ t ∈ frequent, ∀ i < k, t i = s i := by
  have h : ∀ᶠ t in 𝓝 s, ∀ i < k, t i = s i := by
    apply (Set.finite_Iio k).eventually_all.mpr
    intro i _
    exact (continuousAt_apply i s).eventually ((isOpen_discrete {s i}).mem_nhds (mem_singleton _))
  obtain ⟨t,ht,he⟩ := (frequent_dense.inter_nhds_nonempty h)
  exact ⟨t,ht,he⟩

theorem unbounded_with_prefix (s : Mask) (k n : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ i < k, bits F i = s i) ∧
      ∀ σ, AtLeastReversals (deltaC (sectors (gas (bits F)).Z σ)) n a := by
  obtain ⟨t,ht,et⟩ := match_initial s k
  obtain ⟨d,h⟩ := frequent_mem ht
  obtain ⟨m,⟨hm,g⟩,l⟩ := ((finite_signs d h n ha).and (eventually_ge_atTop k)).exists
  exact ⟨take t m, hm, fun i hi => (bits_take (hi.trans_le l)).trans (et i hi),g⟩

end Selection

open Selection in
theorem unbounded_finite_reversals (n : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ F : Finset ℕ, F.Nonempty ∧ ∀ σ, AtLeastReversals (deltaC (sectors (gas (bits F)).Z σ)) n a := by
  obtain ⟨F,u,_,h⟩ := unbounded_with_prefix (fun _ => false) 0 n ha
  exact ⟨F,u,h⟩

end PrimonParity
