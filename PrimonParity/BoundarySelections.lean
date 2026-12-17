import PrimonParity.Unbounded
import PrimonParity.LocalMoments
import PrimonParity.Scaling
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Genuine convergence boundaries for the infinite examples

Both a selection and its complement can have divergent sums of reciprocal
primes. In that case the selected partition diverges at one but its
simple-pole normalization tends to zero. This is compatible with the
universal surplus law.
-/

noncomputable section
open Filter Topology Set Real
namespace PrimonParity

namespace PrimeSystem
variable {ι : Type*} {c : ℝ} (P : PrimeSystem ι c)

theorem divergence_at_boundary (h : ¬Summable (P.q c)) : Tendsto P.Z (𝓝[>] c) atTop := by
  apply tendsto_atTop.mpr
  intro M
  have e : ∃ s : Finset ι, M < ∑ i ∈ s, P.q c i := by
    by_contra! g
    exact h (summable_of_sum_le (fun i => (P.q_pos c i).le) g)
  obtain ⟨s,hs⟩ := e
  have d : Continuous (fun x => ∑ i ∈ s, P.q x i) := by
    apply continuous_finsetSum
    intro i _
    simp_rw [P.q_exp]
    fun_prop
  have g : ∀ᶠ b in 𝓝[>] c, M < ∑ i ∈ s, P.q b i :=
    mem_nhdsWithin_of_mem_nhds (d.continuousAt.eventually (lt_mem_nhds hs))
  filter_upwards [g,self_mem_nhdsWithin] with b hb hbc
  have l (i) : P.q b i ≤ -log (1 - P.q b i) := by
    linarith only [log_le_sub_one_of_pos (sub_pos.mpr (P.q_lt hbc i))]
  have u := (P.sum_neg_log hbc).sum_le_tsum s
    (fun i _ => (P.q_pos b i).le.trans (l i))
  rw [← P.logZ_eq hbc] at u
  exact (hb.le.trans ((Finset.sum_le_sum (fun i _ => l i)).trans u)).trans
    ((log_le_sub_one_of_pos (P.positive hbc)).trans (sub_le_self _ zero_le_one))

theorem exact_abscissa (h : ¬Summable (P.q c)) (x : ℝ) : Summable (P.q x) ↔ c < x := by
  refine ⟨fun hs => lt_of_not_ge fun he => h ?_,fun hx => P.summable hx⟩
  exact .of_nonneg_of_le (fun i => (P.q_pos c i).le)
    (fun i => rpow_le_rpow_of_exponent_le (P.gt_one i).le (neg_le_neg he)) hs

theorem growth_of_reentrance [Nonempty ι] (P : PrimeSystem ι 1)
    {α : ℝ} (h : 0 < α) (g : RegularGrowth P.Z 1 α) (σ : Statistics)
    (e : ReentersAtOne (deltaC (sectors P.Z σ))) : α = 1/2 := by
  by_contra ne
  obtain ⟨u,hu,he⟩ := (nhdsGT_basis 1).mem_iff.mp (P.regular_sign zero_lt_one h g ne σ)
  obtain ⟨x,y,hx,hxy,hy,p,q⟩ := e u hu
  have d : SignType.sign (deltaC (sectors P.Z σ) x) =
      SignType.sign (deltaC (sectors P.Z σ) y) :=
    (he (show x ∈ Ioo 1 u from ⟨hx,hxy.trans hy⟩)).trans
      (he (show y ∈ Ioo 1 u from ⟨hx.trans hxy,hy⟩)).symm
  rw [sign_pos p,sign_neg q] at d
  contradiction

end PrimeSystem

namespace Selection
open Prefix

def opposite (s : Mask) (i : ℕ) := !(s i)

theorem complement_product (s : Mask) {b : ℝ} (hb : 1 < b) :
    (gas s).Z b * (gas (opposite s)).Z b = zeta b := by
  let f := fun i : ℕ => (1 - all.q b i)⁻¹
  have H (t : Mask) : HasProd ({i | t i = true}.mulIndicator f) ((gas t).Z b) :=
    hasProd_subtype_iff_mulIndicator.mp ((gas t).boson_product hb)
  have h : HasProd f (zeta b) := Prefix.enumerate.hasProd_iff.mpr (rationalPrimes.boson_product hb)
  refine (((H s).mul (H (opposite s))).congr_fun ?_).unique h
  intro i
  cases e : s i <;> simp [Set.mulIndicator,e,opposite]

def reciprocal (d : Bool) (s : Mask) (i : ℕ) :=
  if s i = d then (1:ℝ) / prime i else 0

private theorem reciprocal_nn (d : Bool) (s : Mask) (i : ℕ) : 0 ≤ reciprocal d s i := by
  unfold reciprocal
  split <;> positivity

def heavy (d : Bool) (n : ℕ) : Set Mask :=
  {s | ∃ F : Finset ℕ, (n:ℝ) < ∑ i ∈ F, reciprocal d s i}

theorem heavy_open (d : Bool) (n : ℕ) : IsOpen (heavy d n) := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨F,h⟩
  have u : Continuous (fun t => ∑ i ∈ F, reciprocal d t i) := by
    apply continuous_finsetSum
    intro i _
    have e : Continuous (fun v : Bool => if v = d then (1:ℝ)/prime i else 0) :=
      continuous_of_discreteTopology
    exact e.comp (continuous_apply i)
  filter_upwards [u.continuousAt.eventually (lt_mem_nhds h)] with t g using ⟨F,g⟩

theorem heavy_dense (d : Bool) (n : ℕ) : Dense (heavy d n) := by
  intro s
  let f (k i : ℕ) := if i < k then s i else d
  apply mem_closure_of_tendsto (bits_tendsto (t := f) (s := s) (by intro k i h; simp [f,h]))
  filter_upwards with k
  by_contra e
  have v : Summable (reciprocal d (f k)) :=
    summable_of_sum_le (c := (n:ℝ)) (reciprocal_nn d (f k)) fun F => le_of_not_gt (fun h => e ⟨F,h⟩)
  apply Nat.Primes.not_summable_one_div
  apply Prefix.enumerate.summable_iff.mp
  apply v.congr_cofinite
  rw [EventuallyEq,eventually_cofinite]
  apply (Set.finite_Iio k).subset
  intro i hi
  by_contra h
  apply hi
  change reciprocal d (f k) i = 1 / (prime i : ℝ)
  rw [reciprocal,ite_eq_left (by simp [f,show ¬i<k from h])]

def typical : Set Mask := frequent ∩ ⋂ n, heavy true n ∩ heavy false n

theorem typical_dense : Dense typical :=
  Dense.inter_of_Gδ frequent_gdelta
    (IsGδ.iInter_of_isOpen fun n => (heavy_open true n).inter (heavy_open false n))
    frequent_dense (dense_iInter_of_isOpen (fun n => (heavy_open true n).inter (heavy_open false n))
      (fun n => (heavy_dense true n).inter_of_isOpen_left (heavy_dense false n) (heavy_open true n)))

private theorem heavy_not_sum {d : Bool} {s : Mask} (h : ∀ n, s ∈ heavy d n) :
    ¬Summable (reciprocal d s) := by
  intro e
  obtain ⟨n,hn⟩ := exists_nat_gt (∑' i, reciprocal d s i)
  obtain ⟨F,hF⟩ := h n
  exact (hn.trans hF).not_ge (e.sum_le_tsum F fun i _ => reciprocal_nn ..)

private theorem not_sum_true {s : Mask} (h : ¬Summable (reciprocal true s)) :
    ¬Summable ((gas s).q 1) := by
  intro d
  have g : Summable ((fun i => 1/(prime i:ℝ)) ∘
      (Subtype.val : Indices s → ℕ)) := by
    refine d.congr fun i => ?_
    change (prime i.val:ℝ)^(-(1:ℝ)) = 1/(prime i.val:ℝ)
    rw [rpow_neg_one,one_div]
  apply h
  have t := (summable_subtype_iff_indicator (s := {i | s i = true})).mp g
  exact t.congr (fun i => by simp [reciprocal,Set.indicator])

theorem typical_boundary {s : Mask} (h : s ∈ typical) :
    (∀ x, Summable ((gas s).q x) ↔ 1 < x) ∧ Tendsto (gas s).Z (𝓝[>] 1) atTop ∧
    Tendsto (fun x => (x-1)*(gas s).Z x) (𝓝[>] 1) (𝓝 0) ∧
    (∀ σ, ReentersAtOne (deltaC (sectors (gas s).Z σ))) := by
  have H := mem_iInter.mp h.2
  have u := not_sum_true (heavy_not_sum (fun n => (H n).1))
  have v : ¬Summable ((gas (opposite s)).q 1) := by
    apply not_sum_true
    have e : reciprocal true (opposite s) = reciprocal false s := by
      ext i
      cases a : s i <;> simp [reciprocal,opposite,a]
    rw [e]
    exact heavy_not_sum fun n => (H n).2
  refine ⟨(gas s).exact_abscissa u,(gas s).divergence_at_boundary u,?_, (frequent_reversal h.1).2⟩
  apply (zeta_pole.div_atTop ((gas (opposite s)).divergence_at_boundary v)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← complement_product s hx]
  have := (gas (opposite s)).positive hx
  field_simp

end Selection
end PrimonParity
