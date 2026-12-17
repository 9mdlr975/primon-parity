import PrimonParity.Quadratic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The character of discriminant 3352

For odd p, quadratic reciprocity identifies (838/p) with
χ₋₈(p) (p/419). The latter expression is multiplicative, periodic, and
computable by reducing a single power modulo 419.
-/

namespace PrimonParity
namespace RealQuadratic

local instance : Fact (Nat.Prime 419) := ⟨by decide +kernel⟩

def chi8 (n : ℕ) : ℤ := if n%2 = 0 then 0 else if n%8 = 1 ∨ n%8 = 3 then 1 else -1

def chi419 (n : ℕ) : ℤ :=
  let u := n^209 % 419
  if u = 0 then 0 else if u = 1 then 1 else -1

def chi (n : ℕ) := chi8 n * chi419 n

theorem chi419_eq (n : ℕ) : chi419 n = legendreSym 419 n := by
  have e : n^209 % 419 = (legendreSym 419 n : ZMod 419).val := by
    rw [legendreSym.eq_pow, Int.cast_natCast, show 419 / 2 = (209:ℕ) by decide, ← Nat.cast_pow,
      ZMod.val_natCast]
  rw [chi419, e]
  by_cases h : ((n:ℤ) : ZMod 419) = 0
  · rw [(legendreSym.eq_zero_iff 419 _).mpr h]
    decide
  rcases legendreSym.eq_one_or_neg_one 419 h with a|a <;> rw [a] <;> decide

theorem chi_eq (n : ℕ) : chi n = ZMod.χ₈' n * legendreSym 419 n := by
  rw [chi, chi419_eq, ZMod.χ₈'_nat_eq_if_mod_eight]
  rfl

def symbol : QuadraticSymbol where
  χ := chi
  one := by decide +kernel
  mul m n := by
    rw [chi_eq, chi_eq, chi_eq, Nat.cast_mul, Nat.cast_mul, map_mul, legendreSym.mul]
    ring
  values n := by
    simp only [chi, chi8, chi419]
    split_ifs <;> norm_num

theorem periodic (n : ℕ) : chi (n+3352) = chi n := by
  rw [chi_eq, chi_eq, legendreSym, legendreSym]
  simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_ofNat, Int.cast_add, Int.cast_ofNat,
    show (3352:ZMod 8) = 0 by decide, show (3352:ZMod 419) = 0 by decide, add_zero]

theorem splitting (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 2) :
    symbol.χ p = legendreSym p 838 := by
  have ho := hp.out.eq_two_or_odd.resolve_left h
  have he : ZMod.χ₈' p = ZMod.χ₄ p * ZMod.χ₈ p := by
    simpa only [Int.cast_natCast] using ZMod.χ₈'_int_eq_χ₄_mul_χ₈ p
  have er := legendreSym.quadratic_reciprocity' (p := 419) (q := p) (by decide) h
  rw [pow_mul, show (-1:ℤ)^(419/2:ℕ) = -1 by decide, ← ZMod.χ₄_eq_neg_one_pow ho] at er
  change chi p = _
  rw [chi_eq, he, show (838:ℤ) = 2*↑(419:ℕ) by norm_num, legendreSym.mul,
    legendreSym.at_two h, er]
  ring

theorem at_two : symbol.χ 2 = 0 := by decide +kernel

end RealQuadratic
end PrimonParity
