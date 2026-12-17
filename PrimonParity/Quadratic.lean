import PrimonParity.Rational
import PrimonParity.EulerTransform
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Quadratic prime spectra

The splitting rule takes an integral symbol. A split prime contributes two
copies of its norm, a ramified prime contributes one, and an inert prime
contributes one copy of the squared norm. The real Euler product is proved
equal to the corresponding zeta times L-series.
-/

noncomputable section
open Real Filter Topology
namespace PrimonParity

def PrimeSystem.join {ι κ : Type*} {c : ℝ} (P : PrimeSystem ι c) (Q : PrimeSystem κ c) :
    PrimeSystem (ι ⊕ κ) c where
  norm := Sum.elim P.norm Q.norm
  gt_one := by rintro (i|j); exact P.gt_one i; exact Q.gt_one j
  nonneg := P.nonneg
  summable hb := Summable.sum _ (P.summable hb) (Q.summable hb)

theorem PrimeSystem.join_Z {ι κ : Type*} {c b : ℝ} (P : PrimeSystem ι c) (Q : PrimeSystem κ c)
    (h : c < b) : (P.join Q).Z b = P.Z b * Q.Z b :=
  ((P.join Q).boson_product h).unique (HasProd.sum (P.boson_product h) (Q.boson_product h))

structure QuadraticSymbol where
  χ : ℕ → ℤ
  one : χ 1 = 1
  mul : ∀ m n, χ (m*n) = χ m * χ n
  values : ∀ n, χ n = 0 ∨ χ n = 1 ∨ χ n = -1

namespace QuadraticSymbol

variable (C : QuadraticSymbol) {b : ℝ}

def splitSet := {p : Nat.Primes | C.χ p = 1}

def main : PrimeSystem Nat.Primes 1 where
  norm p := if C.χ p = -1 then (p.val : ℝ)^2 else p.val
  gt_one p := by
    have h : (1:ℝ)<p.val := by exact_mod_cast p.property.one_lt
    split
    · exact one_lt_pow₀ h (by decide)
    · exact h
  nonneg := zero_le_one
  summable := by
    intro s hs
    refine .of_nonneg_of_le (fun i => Real.rpow_nonneg (by split <;> positivity) _) ?_
      (rationalPrimes.summable hs)
    intro p
    have h : (1:ℝ)<p.val := by exact_mod_cast p.property.one_lt
    apply Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans h) _ (by linarith)
    split
    · exact le_self_pow₀ h.le (by decide)
    · exact le_rfl

def extra : PrimeSystem C.splitSet 1 where
  norm p := rationalPrimes.norm p.val
  gt_one p := rationalPrimes.gt_one p.val
  nonneg := zero_le_one
  summable h := (rationalPrimes.summable h).subtype (· ∈ C.splitSet)

def gas := C.main.join C.extra

theorem norm_ge_two (i) : 2 ≤ C.gas.norm i := by
  rcases i with p|p
  · change (2:ℝ) ≤ if C.χ p = -1 then (p.val : ℝ)^2 else p.val
    have h : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    split <;> nlinarith
  · change (2:ℝ) ≤ p.val.val
    exact_mod_cast p.val.property.two_le

def L (s : ℝ) := ∑' n : ℕ, (C.χ n : ℝ) * (n:ℝ)^(-s)

theorem summable (hb : 1 < b) : Summable (fun n : ℕ => (C.χ n : ℝ) * (n:ℝ)^(-b)) := by
  refine .of_norm_bounded (Real.summable_nat_rpow.mpr (neg_lt_neg hb)) ?_
  intro n
  have h := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-b)
  rcases C.values n with e|e|e <;> simp [e, Real.norm_of_nonneg h, h]

def hom (hb : 1 < b) : ℕ →*₀ ℝ where
  toFun n := (C.χ n : ℝ) * (n:ℝ)^(-b)
  map_zero' := by simp [Real.zero_rpow (by linarith : -b ≠ 0)]
  map_one' := by simp [C.one]
  map_mul' m n := by
    rw [C.mul, Int.cast_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

theorem product (hb : 1 < b) :
    HasProd (fun p : Nat.Primes => (1 - (C.χ p : ℝ) * rationalPrimes.q b p)⁻¹) (C.L b) :=
  EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := C.hom hb) (C.summable hb).norm

theorem factor (hb : 1 < b) : C.gas.Z b = zeta b * C.L b := by
  rw [gas, PrimeSystem.join_Z _ _ hb]
  have E : HasProd (C.splitSet.mulIndicator (fun p => (1 - rationalPrimes.q b p)⁻¹))
      (C.extra.Z b) := hasProd_subtype_iff_mulIndicator.mp (C.extra.boson_product hb)
  refine ((C.main.boson_product hb).mul E).unique
    (((rationalPrimes.boson_product hb).mul (C.product hb)).congr_fun ?_)
  intro p
  have h : C.main.q b p = if C.χ p = -1 then rationalPrimes.q b p ^ 2
      else rationalPrimes.q b p := by
    unfold PrimeSystem.q main
    dsimp only
    split
    · rw [sq, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      rfl
    · rfl
  rcases C.values p with u|u|u
  · simp [h, Set.mulIndicator, splitSet, u]
  · simp [h, Set.mulIndicator, splitSet, u]
  · simp [h, Set.mulIndicator, splitSet, u]
    rw [show 1 - rationalPrimes.q b p ^ 2 =
      (1 - rationalPrimes.q b p) * (1 + rationalPrimes.q b p) by ring, mul_inv]

end QuadraticSymbol

def gaussianSymbol : QuadraticSymbol where
  χ n := ZMod.χ₄ n
  one := by simp
  mul m n := by rw [Nat.cast_mul, map_mul]
  values n := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> simp

def gaussianZeta := gaussianSymbol.gas.Z

theorem gaussian_regular {b : ℝ} (hb : 1 < b) : Regular gaussianZeta b :=
  gaussianSymbol.gas.regular hb

theorem even_odd {f : ℕ → ℝ} (h : Summable f) :
    ∑' n, f n = (∑' n, f (2*n)) + ∑' n, f (2*n+1) :=
  (tsum_even_add_odd (f := f)
    (h.comp_injective (i := fun n : ℕ => 2*n) (by intro i j he; dsimp at he; omega))
    (h.comp_injective (i := fun n : ℕ => 2*n+1) (by intro i j he; dsimp at he; omega))).symm

private theorem chi4_even (n : ℕ) : gaussianSymbol.χ (2*n) = 0 := by
  change ZMod.χ₄ (↑(2*n : ℕ)) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four, ite_eq_left (by omega)]

private theorem chi4_odd (n : ℕ) : gaussianSymbol.χ (2*n+1) = (-1)^n := by
  change ZMod.χ₄ (↑(2*n+1 : ℕ)) = _
  rw [ZMod.χ₄_eq_neg_one_pow (by omega), show (2*n+1)/2 = n by omega]

theorem chi4_series {b : ℝ} (hb : 1 < b) :
    gaussianSymbol.L b = Euler.transform 2 0 b := by
  have h := gaussianSymbol.summable hb
  unfold QuadraticSymbol.L
  rw [even_odd h, Euler.transform_series (by norm_num : (2:ℝ) ∈ Set.Icc 1 2) hb]
  simp only [chi4_even, Int.cast_zero, zero_mul, tsum_zero, zero_add]
  refine tsum_congr fun n => ?_
  rw [chi4_odd]
  push_cast
  rw [mul_comm (2:ℝ), add_comm]

theorem gaussian_formula {b : ℝ} (hb : 1 < b) :
    gaussianZeta b = zeta b * Euler.transform 2 0 b :=
  (gaussianSymbol.factor hb).trans (by rw [chi4_series hb])

end PrimonParity
