import PrimonParity.DedekindProduct
import PrimonParity.Arithmetic

/-!
# Prime ideals as an Euler system

Every number field enters the same framework, with one mode per nonzero
prime ideal. Repeated absolute norms are kept with their multiplicities.
-/

noncomputable section
open NumberField Ideal
namespace PrimonParity

abbrev PrimeIdeals (K : Type*) [Field K] := {P : Ideal (𝓞 K) // Prime P}

variable (K : Type*) [Field K] [NumberField K]

namespace NumberFieldGas

theorem ideal_cover (I : Ideal (𝓞 K)) (h : I ≠ 1) : ∃ P : PrimeIdeals K, P.val ∣ I := by
  obtain ⟨p,P,hP,e⟩ := cover K I h
  exact ⟨⟨P,prime_fiber K p P hP⟩,e⟩

theorem has_prime : Nonempty (PrimeIdeals K) :=
  (ideal_cover K 0 zero_ne_one).nonempty

theorem norm_gt (P : PrimeIdeals K) : (1:ℝ) < absNorm P.val := by
  have t : 1 < absNorm P.val := by
    rw [Nat.one_lt_iff_ne_zero_and_ne_one,ne_eq,absNorm_eq_zero_iff,ne_eq,absNorm_eq_one_iff,
      ← Ideal.one_eq_top,← Ideal.zero_eq_bot]
    exact ⟨P.property.ne_zero,P.property.ne_one⟩
  exact_mod_cast t

end NumberFieldGas

open NumberFieldGas in
def idealPrimes : PrimeSystem (PrimeIdeals K) 1 where
  norm I := absNorm I.val
  gt_one := norm_gt K
  nonneg := zero_le_one
  summable h := (ideal_sum K h).summable.subtype _

theorem dedekind_product {b : ℝ} (h : 1 < b) :
    HasProd (fun P : PrimeIdeals K => (1 - (absNorm P.val : ℝ)^(-b))⁻¹) (dedekind K b) := by
  classical
  have a := NumberFieldGas.ideal_sum K h
  have d := dedekind_pos K h
  rw [← a.tsum_eq] at d ⊢
  have t := Sieve.grouped_product (fun P : PrimeIdeals K => ({P.val} : Finset (Ideal (𝓞 K))))
    (fun P I hI => Finset.mem_singleton.mp hI ▸ P.property)
    (fun _ _ e => Finset.disjoint_singleton.mpr (Subtype.val_injective.ne e))
    (fun I hi => by
      obtain ⟨P,w⟩ := NumberFieldGas.ideal_cover K I hi
      exact ⟨P,P.val,Finset.mem_singleton_self _,w⟩)
    (NumberFieldGas.ideal_mul K b) (by simp [NumberFieldGas.idealTerm]) a.summable d.ne'
  exact t.congr_fun fun _ => by rw [Finset.prod_singleton]; rfl

theorem dedekind_eq_product {b : ℝ} (h : 1 < b) :
    dedekind K b = (idealPrimes K).Z b :=
  (dedekind_product K h).unique ((idealPrimes K).boson_product h)

theorem dedekind_regular {b : ℝ} (h : 1 < b) : Regular (dedekind K) b := by
  let _ := NumberFieldGas.has_prime K
  have h₂ : 1 < 2*b := by linarith
  have d := (dedekind_critical K).shape
  refine ⟨dedekind_pos K h,dedekind_pos K h₂,?_,⟨_,_,d.jet h⟩,⟨_,_,d.jet h₂⟩⟩
  rw [orderParam,dedekind_eq_product K h,dedekind_eq_product K h₂]
  exact (idealPrimes K).mass_lt h

theorem dedekind_potential {b : ℝ} (h : 1 < b) :
    potential (dedekind K) b =
      2 * ∑' P : PrimeIdeals K, Real.artanh ((absNorm P.val:ℝ)^(-b)) := by
  rw [potential,orderParam,dedekind_eq_product K h,dedekind_eq_product K (by linarith : 1 < 2*b)]
  exact (idealPrimes K).artanh_sum h

theorem number_field_sign {b : ℝ} (h : 1 < b) (a : Statistics) :
    SignType.sign (deltaC (sectors (dedekind K) a) b) =
    SignType.sign (test (potential (dedekind K)) b) :=
  universal_sign (dedekind_regular K h) (zero_lt_one.trans h) a

end PrimonParity
