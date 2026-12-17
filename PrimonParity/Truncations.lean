import PrimonParity.WarmPrefix
import PrimonParity.MiddleGrid
import PrimonParity.ColdGrid
import PrimonParity.ColdPrefix
import PrimonParity.Transverse
import PrimonParity.UniquenessQ

/-!
# All initial prime truncations

The endpoints k = 0 and k = 1 are degenerate. Every initial segment of
length at least two has one strict reversal on the entire positive
temperature axis, and its temperature is below one.
-/

noncomputable section
open Set
namespace PrimonParity
namespace Prefix
open Cache

theorem middle {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : 1.25 ≤ b) (hu : b ≤ 15/8) : safe k b := by
  have l : arg 320 ≤ b := by norm_num [arg]; linarith
  have u : b ≤ arg 480 := by norm_num [arg]; linarith
  rcases le_total k 192 with h|h
  · exact (MiddleGrid.finite l u hk h).1
  · exact Or.inl (MiddleGrid.unbounded l u h)

theorem cold {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : 15/8 ≤ b) (hu : b ≤ 4) : safe k b := by
  have l : arg 480 ≤ b := by norm_num [arg]; linarith
  have u : b ≤ arg 1024 := by norm_num [arg]; exact hu
  rcases le_total k 32 with h|h
  · exact (ColdGrid.finite l u hk h).1
  · exact Or.inr (cold_extend hb h
      ((ColdGrid.finite l u (by decide : 2 ≤ 32) le_rfl).2 rfl rfl))

theorem zero_slope {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : 0 < b) (e : score k b = 0) :
    deriv (score k) b < 0 := by
  rcases le_or_gt b 1 with h|h
  · exact ((hot hk hb h).ne' e).elim
  refine negative_at_zero (by omega) hb ?_ e
  rcases le_total b 1.25 with h₁|h₁
  · exact warm hk h h₁
  rcases le_total b (15/8) with h₂|h₂
  · exact middle hk h₁ h₂
  rcases le_total b 4 with h₃|h₃
  · exact cold hk h₂ h₃
  · exact Or.inr (beyond_four hk h₃)

theorem score_crossing {k : ℕ} (hk : 2 ≤ k) : ∃ b ∈ Ioo (1:ℝ) 4, ReversalAt (score k) 0 b :=
  reversal_of_transverse (fun _ h => (score_deriv (by omega : 0 < k) h).continuousAt)
    (fun _ h => zero_slope hk h) zero_lt_one (by norm_num)
    (hot hk zero_lt_one le_rfl) (beyond_four hk le_rfl)

end Prefix

/-- Unique strict crossing for the first k rational primes. No lower bound on
inverse temperature is imposed other than positivity. -/
theorem truncation_reversal {k : ℕ} (hk : 2 ≤ k) :
    ∃! b, b ∈ Ioo (1:ℝ) 4 ∧ ∀ a, ReversalAt (deltaC (sectors (truncation k).Z a)) 0 b := by
  obtain ⟨b,hb,h⟩ := Prefix.score_crossing hk
  have s := fun {t : ℝ} (ht : 0 < t) a => Prefix.sign (by omega : 0 < k) ht a
  have d (a : Statistics) : ReversalAt (deltaC (sectors (truncation k).Z a)) 0 b := by
    refine ⟨h.above,?_,?_,?_⟩
    · rw [← sign_eq_zero_iff,s h.above,h.zero,sign_zero]
    · intro x hx l
      rw [← sign_eq_one_iff,s hx,sign_eq_one_iff]
      exact h.hot hx l
    · intro x e
      rw [← sign_eq_neg_one_iff,s (h.above.trans e),sign_eq_neg_one_iff]
      exact h.cold e
  exact ⟨b,⟨hb,d⟩,fun x e => ((d .boson).unique (e.2 .boson).above).mp (e.2 .boson).zero⟩

/-- The crossing for each initial segment lies strictly below T = 1. -/
theorem truncation_temperature {k : ℕ} (hk : 2 ≤ k) :
    ∃! t, CriticalTemperature (truncation k).Z t ∧ t ∈ Ioo (1/4 : ℝ) 1 := by
  obtain ⟨b,⟨hb,H⟩,_⟩ := truncation_reversal hk
  have h := CriticalTemperature.of_reversal (b := b) (Z := (truncation k).Z)
    (fun a => ⟨hb.1, (H a).zero, fun _ hx => (H a).hot (zero_lt_one.trans hx), (H a).cold⟩)
  have l : 1/4 < b⁻¹ := by
    rw [one_div,inv_lt_inv₀ (by norm_num) (zero_lt_one.trans hb.1)]
    exact hb.2
  exact ⟨b⁻¹,⟨h,l,h.physical.2⟩,fun x hx =>
    (h.unique .boson hx.1.physical).mp (sub_eq_zero.mpr (hx.1.equal .boson))⟩

theorem empty_odd (b : ℝ) (a : Statistics) : (sectors (truncation 0).Z a).minus b = 0 := by
  simp [sectors, orderParam, PrimeSystem.Z]

theorem one_prime_no_crossing : ¬∃ t, CriticalTemperature (truncation 1).Z t := by
  rintro ⟨t,h⟩
  have ht := h.physical.1
  have lt := h.low .boson (t/2) ⟨by linarith,by linarith⟩
  exact lt.ne (sub_eq_zero.mp (one_prime (inv_pos.mpr (half_pos ht)) .boson))

/-- The sharp onset among nonempty initial segments is k = 2. -/
theorem sharp_onset (k : ℕ) (hk : 0 < k) :
    (∃ t, CriticalTemperature (truncation k).Z t) ↔ 2 ≤ k := by
  constructor
  · intro h
    by_contra! a
    have : k = 1 := by omega
    subst k
    exact one_prime_no_crossing h
  · intro h
    obtain ⟨t,ht,_⟩ := truncation_temperature h
    exact ⟨t,ht.1⟩

end PrimonParity
