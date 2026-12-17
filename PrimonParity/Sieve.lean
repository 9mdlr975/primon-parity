import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A grouped Euler product by sieving

We remove multiples one prime at a time in a cancellative monoid. The
groups need not be singletons. For integral ideals they will be the
prime ideals over one rational prime. The argument does not assume that
the underlying ring is a principal ideal domain.
-/

noncomputable section
open Filter Topology Finset
open scoped Classical
namespace PrimonParity.Sieve

variable {M : Type*} [CommMonoidWithZero M] {w : M → ℝ}

def sift (w : M → ℝ) (s : Finset M) (x : M) : ℝ :=
  if ∀ p ∈ s, ¬p ∣ x then w x else 0

theorem norm_sift (w : M → ℝ) (s : Finset M) (x : M) : ‖sift w s x‖ ≤ ‖w x‖ := by
  unfold sift
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem summable_sift (h : Summable w) (s : Finset M) : Summable (sift w s) :=
  .of_norm_bounded h.norm (norm_sift w s)

variable [IsCancelMulZero M] [Subsingleton Mˣ]

private theorem sift_mul (hm : ∀ x y, w (x*y) = w x * w y)
    {s : Finset M} (hs : ∀ p ∈ s, Prime p) {p : M} (hp : Prime p) (hn : p ∉ s) (x : M) :
    sift w s (p*x) = w p * sift w s x := by
  have e : (∀ q ∈ s, ¬q ∣ p*x) ↔ (∀ q ∈ s, ¬q ∣ x) := by
    refine forall_congr' fun q => forall_congr' fun hq => ?_
    have d : ¬q ∣ p := fun k => hn ((associated_iff_eq.mp
      (((hs q hq).dvd_prime_iff_associated hp).mp k)) ▸ hq)
    rw [(hs q hq).dvd_mul, or_iff_right d]
  simp only [sift, e]
  split <;> simp [hm]

private theorem sift_insert (hm : ∀ x y, w (x*y) = w x * w y)
    (h : Summable w) {s : Finset M} (hs : ∀ p ∈ s, Prime p)
    {p : M} (hp : Prime p) (hn : p ∉ s) :
    ∑' x, sift w (insert p s) x = (1 - w p) * ∑' x, sift w s x := by
  let f x := sift w s x - sift w (insert p s) x
  have u : Function.support f ⊆ Set.range (fun x => p*x) := by
    intro x hx
    by_cases e : p ∣ x
    · obtain ⟨y,rfl⟩ := e
      exact ⟨y,rfl⟩
    · exfalso
      apply hx
      simp [f, sift, e]
  have e (x : M) : f (p*x) = w p * sift w s x := by
    rw [show f (p*x) = sift w s (p*x) - sift w (insert p s) (p*x) from rfl,
      sift_mul hm hs hp hn]
    have d : sift w (insert p s) (p*x) = 0 := by
      simp [sift]
    rw [d, sub_zero]
  have t := (mul_right_injective₀ hp.ne_zero).tsum_eq u
  simp_rw [e] at t
  unfold f at t
  rw [(summable_sift h s).tsum_sub (summable_sift h _), tsum_mul_left] at t
  rw [sub_mul, one_mul, t, sub_sub_cancel]

theorem sift_eq (hm : ∀ x y, w (x*y) = w x * w y)
    (h : Summable w) {s : Finset M} (hs : ∀ p ∈ s, Prime p) :
    ∑' x, sift w s x = (∏ p ∈ s, (1 - w p)) * ∑' x, w x := by
  induction s using Finset.induction_on with
  | empty => simp [sift]
  | @insert p s hn ih =>
    have H : ∀ q ∈ s, Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    rw [sift_insert hm h H (hs p (mem_insert_self ..)) hn, ih H, prod_insert hn, mul_assoc]

/-- A general grouped product. The support and primality assumptions are
on the index map, so there is no choice of a factorization of each x. -/
theorem grouped_product {ι : Type*} (P : ι → Finset M)
    (hP : ∀ i, ∀ p ∈ P i, Prime p)
    (separate : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (cover : ∀ x : M, x ≠ 1 → ∃ i, ∃ p ∈ P i, p ∣ x)
    (hm : ∀ x y, w (x*y) = w x * w y) (h1 : w 1 = 1) (h : Summable w)
    (hn : (∑' x, w x) ≠ 0) :
    HasProd (fun i => (∏ p ∈ P i, (1 - w p))⁻¹) (∑' x, w x) := by
  let F (s : Finset ι) := s.biUnion P
  have prime (s : Finset ι) (p) (hp : p ∈ F s) : Prime p := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact hP _ _ hi
  have t : Tendsto (fun s => ∑' x, sift w (F s) x) atTop (𝓝 1) := by
    let g (x : M) : ℝ := if x = 1 then 1 else 0
    have ge : ∑' x, g x = 1 := by simp [g]
    rw [← ge]
    refine tendsto_tsum_of_dominated_convergence h.norm ?_
      (Eventually.of_forall fun s x => norm_sift w (F s) x)
    intro x
    apply tendsto_const_nhds.congr'
    by_cases e : x = 1
    · subst x
      filter_upwards with s
      have f (p) (hp : p ∈ F s) := (prime s p hp).not_dvd_one
      simp [g,sift,h1]
      exact f
    · obtain ⟨i,p,hp,d⟩ := cover x e
      filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
      have l : p ∈ F s := mem_biUnion.mpr ⟨i,hs (mem_singleton_self _),hp⟩
      rw [sift, ite_eq_right (fun k => k p l d), show g x = 0 by simp [g,e]]
  have u := (t.div_const (∑' x, w x)).inv₀ (by exact mul_ne_zero one_ne_zero (inv_ne_zero hn))
  rw [one_div, inv_inv] at u
  apply u.congr'
  filter_upwards with s
  rw [sift_eq hm h (prime s), mul_div_cancel_right₀ _ hn]
  unfold F
  rw [prod_biUnion, prod_inv_distrib]
  exact fun i _ j _ hij => separate i j hij

end PrimonParity.Sieve
