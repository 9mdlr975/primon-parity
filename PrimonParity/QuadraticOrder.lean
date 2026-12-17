import PrimonParity.DedekindProduct
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Quadratic integers for a squarefree radicand congruent to 2 or 3 modulo 4

The norm and two traces show that an integral element has integral
coordinates. Thus the generator has index one, including at the prime 2.
-/

noncomputable section
open NumberField Polynomial
namespace PrimonParity

structure Radicand where
  d : ℤ
  free : Squarefree d
  residue : d % 4 = 2 ∨ d % 4 = 3

namespace Radicand

def gaussian : Radicand := ⟨-1, (isUnit_one.neg).squarefree, by decide⟩

def real838 : Radicand where
  d := 838
  free := by exact_mod_cast (Int.squarefree_natCast.mpr (by decide +kernel : Squarefree (838:ℕ)))
  residue := by decide

private theorem mod_sq (a : ℤ) : a^2 % 4 = a % 2 := by
  rw [sq, Int.mul_emod]
  have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases this with h|h|h|h <;> rw [h] <;> omega

variable (D : Radicand)

theorem ne_zero : D.d ≠ 0 := by have := D.residue; omega

theorem no_root (x : ℚ) : x^2 ≠ D.d := by
  intro hx
  have e : IsIntegral ℤ (x^2) := by
    rw [hx]
    exact isIntegral_algebraMap (x := D.d)
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.of_pow (by decide) e)
  change (m:ℚ) = x at hm
  rw [← hm] at hx
  have E : m^2 = D.d := by exact_mod_cast hx
  have h := mod_sq m
  rw [E] at h
  have := D.residue
  omega

abbrev K := QuadraticAlgebra ℚ (D.d : ℚ) 0

instance nonroot : Fact (∀ r : ℚ, r^2 ≠ D.d + (0:ℚ)*r) :=
  ⟨fun r => by simpa using D.no_root r⟩

instance isNumberField : NumberField D.K := NumberField.of_module_finite ℚ D.K

theorem degree : Module.finrank ℚ D.K = 2 := QuadraticAlgebra.finrank_eq_two ..

def root : D.K := QuadraticAlgebra.omega

theorem root_square : D.root ^ 2 = algebraMap ℚ D.K (D.d : ℚ) := by
  rw [root, sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]

theorem root_integral : IsIntegral ℤ D.root := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [D.root_square, map_intCast]
  exact isIntegral_algebraMap (x := D.d)

def theta : 𝓞 D.K := ⟨D.root, D.root_integral⟩

private theorem coordinates_integral {x : D.K} (h : IsIntegral ℤ x) :
    IsIntegral ℤ (2 * x.re) ∧ IsIntegral ℤ (x.re*x.re - D.d*x.im*x.im) := by
  have s : IsIntegral ℤ (star x) :=
    IsIntegral.map_of_comp_eq (RingHom.id ℤ) (starRingEnd D.K) (Subsingleton.elim _ _) h
  have ht := h.add s
  have hn := h.mul s
  rw [← QuadraticAlgebra.algebraMap_trace_eq_add_star, isIntegral_algebraMap_iff,
    QuadraticAlgebra.trace_def, zero_mul, add_zero] at ht
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, isIntegral_algebraMap_iff,
    QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero] at hn
  exact ⟨ht,hn⟩

private theorem half_coordinates {x : D.K} (h : IsIntegral ℤ x) :
    ∃ a b n : ℤ, (a:ℚ) = 2*x.re ∧ (b:ℚ) = 2*x.im ∧ a^2 = D.d*b^2 + 4*n := by
  obtain ⟨e,f⟩ := D.coordinates_integral h
  have g := (D.coordinates_integral (h.mul D.root_integral)).1
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp e
  obtain ⟨n,hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp f
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.isIntegral_iff.mp g
  change (a:ℚ) = _ at ha
  change (n:ℚ) = _ at hn
  change (u:ℚ) = _ at hu
  simp only [root, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
    mul_zero, zero_add, mul_one] at hu
  have h₁ : u^2 = D.d * (a^2 - 4*n) := by
    have : (u:ℚ)^2 = (D.d:ℚ) * ((a:ℚ)^2 - 4*n) := by rw [hu,ha,hn]; ring
    exact_mod_cast this
  obtain ⟨b,hb⟩ := D.free.isRadical 2 u ⟨_,h₁⟩
  have e₂ : (D.d:ℚ) * b = u := by exact_mod_cast hb.symm
  have H : (b:ℚ) = 2*x.im := by
    apply mul_left_cancel₀ (show (D.d:ℚ) ≠ 0 by exact_mod_cast D.ne_zero)
    rw [e₂,hu]
    ring
  refine ⟨a,b,n,ha,H,?_⟩
  have : (a:ℚ)^2 = (D.d:ℚ)*b^2 + 4*n := by rw [ha,H,hn]; ring
  exact_mod_cast this

private theorem both_even {a b n : ℤ} (h : a^2 = D.d*b^2 + 4*n) : 2 ∣ a ∧ 2 ∣ b := by
  have g := congrArg (fun x => x % 4) h
  change a^2 % 4 = (D.d*b^2 + 4*n) % 4 at g
  rw [mod_sq, Int.add_emod, Int.mul_emod D.d, mod_sq, Int.mul_emod 4] at g
  rcases D.residue with hd|hd <;> rw [hd] at g <;> omega

theorem integral_basis (x : 𝓞 D.K) : ∃ a b : ℤ, x = a + b * D.theta := by
  obtain ⟨a,b,_,ha,hb,e⟩ := D.half_coordinates (x := (x:D.K)) x.2
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := D.both_even e
  push_cast at ha hb
  refine ⟨u,v,?_⟩
  apply NumberField.RingOfIntegers.ext
  change (x:D.K) = algebraMap (𝓞 D.K) D.K _
  rw [map_add, map_mul, map_intCast, map_intCast]
  change (x:D.K) = u + v*D.root
  ext <;> simp [root] <;> linarith

theorem exponent_one : RingOfIntegers.exponent D.theta = 1 := by
  rw [RingOfIntegers.exponent_eq_one_iff]
  apply top_unique
  intro x _
  obtain ⟨a,b,rfl⟩ := D.integral_basis x
  have h : D.theta ∈ Algebra.adjoin ℤ ({D.theta} : Set (𝓞 D.K)) :=
    Algebra.subset_adjoin (Set.mem_singleton D.theta)
  exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.mul_mem _
    (Subalgebra.intCast_mem _ _) h)

theorem minpoly_theta : minpoly ℤ D.theta = X^2 - C D.d := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  rw [← minpoly.isIntegrallyClosed_eq_field_fractions ℚ D.K D.theta.isIntegral,
    Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, algebraMap_int_eq]
  symm
  apply minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two D.no_root)
    _ (monic_X_pow_sub_C _ (by decide))
  change aeval D.root _ = 0
  rw [map_sub, map_pow, aeval_X, aeval_C, D.root_square, sub_self]

end Radicand
end PrimonParity
