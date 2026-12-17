import PrimonParity.IntervalBounds
import PrimonParity.Taylor

/-!
# Certified moments at integral centres

The computation uses the factorial expression for successive differences
of the cumulative Pascal weights. The only transcendental quantities
needed here are the logarithms enclosed in `LogBounds`.
-/

namespace PrimonParity.Fixed
open Euler Real Finset

private theorem first_weight (k : ℕ) : weight k 0 + 1 = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [weight, ite_eq_left rfl, pow_succ]
    omega

private theorem weight_diff (k n : ℕ) : weight k (n+1) + k.choose (n+1) = weight k n := by
  induction k generalizing n with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight, ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_one, Nat.choose_succ_succ', weight]
    cases n with
    | zero =>
      rw [ite_eq_left rfl, Nat.choose_zero_right]
      have := ih 0
      have := first_weight k
      omega
    | succ n =>
      rw [ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_one]
      have := ih (n+1)
      have := ih n
      omega

def fastWeight (k : ℕ) : ℕ → ℕ
  | 0 => 2^k - 1
  | i+1 => fastWeight k i - k.factorial / ((i+1).factorial * (k-(i+1)).factorial)

theorem fastWeight_eq {k i : ℕ} (hi : i ≤ k) : fastWeight k i = weight k i := by
  induction i with
  | zero => rw [fastWeight, ← first_weight, Nat.add_sub_cancel]
  | succ i ih =>
    rw [fastWeight, ih (by omega), ← Nat.choose_eq_factorial_div_factorial hi, ← weight_diff k i,
      Nat.add_sub_cancel]

def numerator : Family → ℕ → ℕ
  | .two, _ => 2^192
  | _, i => fastWeight 192 i

theorem numerator_eq {F : Family} {i : ℕ} (hi : i < F.count) :
    numerator F i = F.mult i := by
  cases F with
  | eta | chi4 => exact fastWeight_eq (le_of_lt hi)
  | two => rfl

def component (c x a j v : ℕ) := (c * den * v^j) / (2^192 * den^j * x^a)

def absoluteBox (c x a j : ℕ) : Box :=
  ⟨component c x a j (logLo x), (component c x a j (logHi x) + 1 : ℕ)⟩

theorem absolute_valid (c a j : ℕ) {x : ℕ} (hx : 0 < x) :
    Holds (absoluteBox c x a j) ((c:ℝ)/2^192 * (log x ^ j * ((x:ℝ)^a)⁻¹)) := by
  have h := log_bounds hx
  have d := den_pos
  have l := (div_bounds (c * den * logLo x ^ j)
    (by positivity : 0 < 2^192 * den^j * x^a)).1
  have u := (div_bounds (c * den * logHi x ^ j)
    (by positivity : 0 < 2^192 * den^j * x^a)).2
  have h₀ := mul_nonneg den_real.le (log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x))
  have e : (den:ℝ) * ((c:ℝ)/2^192 * (log x ^ j * ((x:ℝ)^a)⁻¹)) =
      (c * (den:ℝ) * (den * log x)^j) / (2^192 * (den:ℝ)^j * (x:ℝ)^a) := by
    rw [mul_pow]
    field_simp
  unfold Holds absoluteBox component
  simp only [Int.cast_add, Int.cast_one, Int.cast_natCast, Nat.cast_add, Nat.cast_one, e]
  have hc : 0 ≤ (c:ℝ) * den := mul_nonneg (Nat.cast_nonneg _) den_real.le
  have hd : 0 ≤ (2:ℝ)^192 * (den:ℝ)^j * (x:ℝ)^a :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg den_real.le _)) (by positivity)
  constructor
  · refine l.trans ?_
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h.1 j) hc) hd
  · apply le_trans _ u
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ h₀ h.2 j) hc) hd

def signedBox (F : Family) (a j i : ℕ) : Box :=
  let v := absoluteBox (numerator F i) (F.base i) a j
  if (i+j) % 2 = 0 then v else v.neg

private theorem signed_valid {F : Family} {i : ℕ} (hi : i < F.count) (a j : ℕ) :
    Holds (signedBox F a j i) (F.coef i * atom j (F.base i) a) := by
  have hp : 0 < F.base i := (F.base_range hi).1
  have hr : (0:ℝ) < F.base i := by exact_mod_cast hp
  have e : F.coef i * atom j (F.base i) a = (-1:ℝ)^(i+j) *
      (F.mult i / (2:ℝ)^192 * (log (F.base i)^j * ((F.base i:ℝ)^a)⁻¹)) := by
    rw [Family.coef, atom, neg_mul, exp_neg, exp_nat_mul, exp_log hr, pow_add]
    ring
  rw [e, signedBox, numerator_eq hi]
  have h := absolute_valid (F.mult i) a j hp
  rw [show (-1:ℝ)^(i+j) = (-1:ℝ)^((i+j)%2) by
    conv_lhs => rw [← Nat.mod_add_div (i+j) 2, pow_add, pow_mul]
    norm_num]
  split
  next he => rw [he, pow_zero, one_mul]; exact h
  next he => rw [show (i+j)%2 = 1 by omega, pow_one, neg_one_mul]; exact h.neg

def partialMoment (F : Family) (a j : ℕ) : ℕ → Box
  | 0 => Box.integer 0
  | n+1 => (partialMoment F a j n).add (signedBox F a j n)

def moment (F : Family) (a j : ℕ) := partialMoment F a j F.count

theorem moment_valid (F : Family) (a j : ℕ) :
    Holds (moment F a j) (F.poly j a) := by
  suffices ∀ n ≤ F.count, Holds (partialMoment F a j n)
      (∑ i ∈ range n, F.coef i * atom j (F.base i) a) from this F.count le_rfl
  intro n hn
  induction n with
  | zero => rw [partialMoment, sum_range_zero]; exact Holds.zero
  | succ n ih =>
    rw [partialMoment, sum_range_succ]
    exact (ih (by omega)).add (signed_valid hn a j)

end PrimonParity.Fixed
