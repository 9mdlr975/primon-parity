import PrimonParity.PrimeBlock

/-!
# Infinitely many reversals using distinct ordinary primes

In the product topology on selections, opposite signs inside any one
window form an open condition. The remote block construction makes that
condition dense. Baire's theorem then produces a dense set of selections
with sign changes accumulating at the warm boundary.
-/

noncomputable section
open Set Filter Topology
namespace PrimonParity

/-- Both strict signs occur, in this order, inside the given window. -/
def Changes (f : ℝ → ℝ) (a : ℝ) :=
  ∃ x y : ℝ, 1 < x ∧ x < y ∧ y < a ∧ 0 < f x ∧ f y < 0

def ReentersAtOne (f : ℝ → ℝ) := ∀ a : ℝ, 1 < a → Changes f a

namespace Selection

theorem bits_tendsto {t : ℕ → Mask} {s : Mask}
    (ht : ∀ n i, i < n → t n i = s i) : Tendsto t atTop (𝓝 s) := by
  rw [tendsto_pi_nhds]
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n h using (ht n i h).symm

theorem changes_open (a : ℝ) : IsOpen {s : Mask | Changes (testValue s) a} := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨x,y,hx,hxy,hy,p,q⟩
  filter_upwards [(continuous_test hx).continuousAt.eventually (lt_mem_nhds p),
    (continuous_test (hx.trans hxy)).continuousAt.eventually (gt_mem_nhds q)] with t pt qt
  exact ⟨x,y,hx,hxy,hy,pt,qt⟩

theorem preserve_bits (s : Mask) (k : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ i < k, bits F i = s i) ∧ Changes (testValue (bits F)) a := by
  let L := insert k ((Finset.range k).filter fun i => s i = true)
  have hk : k ∈ L := Finset.mem_insert_self ..
  obtain ⟨n,m,hf,_,x,y,hx,hxy,hy,p,q⟩ := extension hk ha
  let F := block L n m
  have H : F.Nonempty := ⟨k,Finset.mem_union_left _ hk⟩
  refine ⟨F,H,?_,x,y,hx,hxy,hy,?_,?_⟩
  · intro i hi
    have e : i ∉ Finset.Ico n m := fun l =>
      (hi.trans (hf _ hk)).not_ge (Finset.mem_Ico.mp l).1
    simp [bits,F,block,L,e,hi,hi.ne]
  · rw [← sign_eq_one_iff, finite_sign H hx,sign_eq_one_iff]
    exact p
  · rw [← sign_eq_neg_one_iff, finite_sign H (hx.trans hxy),sign_eq_neg_one_iff]
    exact q

theorem changes_dense {a : ℝ} (ha : 1 < a) : Dense {s : Mask | Changes (testValue s) a} := by
  intro s
  choose F _ e h using fun k => preserve_bits s k ha
  exact mem_closure_of_tendsto (bits_tendsto (t := fun k => bits (F k)) e) (Eventually.of_forall h)

/-- Selections with infinitely many occurrences of both bits. -/
def twoSided (s : Mask) := {i | s i = true}.Infinite ∧ {i | s i = false}.Infinite

private def rich (n : ℕ) : Set Mask := {s | ∃ i ≥ n, ∃ j ≥ n, s i = true ∧ s j = false}

private theorem rich_open (n : ℕ) : IsOpen (rich n) := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨i,hi,j,hj,ei,ej⟩
  have u (k : ℕ) : ∀ᶠ t in 𝓝 s, t k = s k :=
    (continuousAt_apply k s).eventually ((isOpen_discrete {s k}).mem_nhds (mem_singleton _))
  filter_upwards [u i,u j] with t h g
  exact ⟨i,hi,j,hj,h.trans ei,g.trans ej⟩

private theorem rich_dense (n : ℕ) : Dense (rich n) := by
  intro s
  let t : ℕ → Mask := fun k i => if i < n+k then s i else decide (i = n+k)
  refine mem_closure_of_tendsto (bits_tendsto (t := t) (by
    intro k i hi
    simp [t, show i < n+k by omega])) ?_
  filter_upwards with k
  exact ⟨n+k,by omega,n+k+1,by omega,by simp [t],by simp [t]⟩

def frequent : Set Mask := ⋂ n : ℕ, rich n ∩
  {s | Changes (testValue s) (1 + 1/(n+1:ℝ))}

theorem frequent_gdelta : IsGδ frequent :=
  IsGδ.iInter_of_isOpen fun n => (rich_open n).inter (changes_open _)

theorem frequent_dense : Dense frequent := by
  apply dense_iInter_of_isOpen
  · exact fun n => (rich_open n).inter (changes_open _)
  · intro n
    exact (rich_dense n).inter_of_isOpen_left (changes_dense (by simp; positivity)) (rich_open n)

theorem frequent_mem {s : Mask} (h : s ∈ frequent) :
    twoSided s ∧ ReentersAtOne (testValue s) := by
  rw [frequent,mem_iInter] at h
  refine ⟨⟨infinite_of_not_bddAbove ?_,infinite_of_not_bddAbove ?_⟩,?_⟩
  · rintro ⟨n,hn⟩
    obtain ⟨i,hi,_,_,e,_⟩ := (h (n+1)).1
    exact (Nat.not_succ_le_self n) (hi.trans (hn e))
  · rintro ⟨n,hn⟩
    obtain ⟨_,_,i,hi,_,e⟩ := (h (n+1)).1
    exact (Nat.not_succ_le_self n) (hi.trans (hn e))
  · intro a ha
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    obtain ⟨x,y,hx,hxy,hy,p,q⟩ := (h n).2
    exact ⟨x,y,hx,hxy,hy.trans (by linarith),p,q⟩

theorem to_capacity {s : Mask} [Nonempty (Indices s)] {a : ℝ}
    (h : Changes (testValue s) a) (σ : Statistics) :
    Changes (deltaC (sectors (gas s).Z σ)) a := by
  obtain ⟨x,y,hx,hxy,hy,p,q⟩ := h
  refine ⟨x,y,hx,hxy,hy,?_,?_⟩
  · rwa [← sign_eq_one_iff,gas_sign s hx,sign_eq_one_iff]
  · rwa [← sign_eq_neg_one_iff,gas_sign s (hx.trans hxy),sign_eq_neg_one_iff]

theorem frequent_reversal {s : Mask} (h : s ∈ frequent) :
    twoSided s ∧ ∀ σ, ReentersAtOne (deltaC (sectors (gas s).Z σ)) := by
  obtain ⟨d,r⟩ := frequent_mem h
  obtain ⟨i,hi⟩ := d.1.nonempty
  let _ : Nonempty (Indices s) := ⟨⟨i,hi⟩⟩
  exact ⟨d, fun σ a ha => to_capacity (r a ha) σ⟩

end Selection

open Selection in
/-- In fact the set of such prime selections contains a dense countable
intersection of open sets. The selected and omitted primes are both infinite. -/
theorem infinite_reversals :
    Dense {s : Mask | twoSided s ∧ ∀ σ, ReentersAtOne (deltaC (sectors (gas s).Z σ))} :=
  frequent_dense.mono fun _ h => frequent_reversal h

end PrimonParity
