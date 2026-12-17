import PrimonParity.Sieve
import PrimonParity.NumberFields
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind

/-!
# The ideal Euler product of the Dedekind zeta function

Regrouping the absolutely convergent ideal series by rational primes
allows direct use of splitting information, including ramification.
-/

noncomputable section
open NumberField Ideal Filter Topology
namespace PrimonParity.NumberFieldGas

variable (K : Type*) [Field K] [NumberField K]

def idealTerm (b : ℝ) (I : Ideal (𝓞 K)) := (absNorm I : ℝ) ^ (-b)

theorem ideal_mul (b : ℝ) (I J : Ideal (𝓞 K)) :
    idealTerm K b (I*J) = idealTerm K b I * idealTerm K b J := by
  rw [idealTerm, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rfl

theorem group_norm (b : ℝ) (n : ℕ) :
    ∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, idealTerm K b I =
    idealCount K n * (n:ℝ)^(-b) := by
  rw [← show (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℝ) = idealCount K n from rfl,
    ← nsmul_eq_mul, ← tsum_const]
  exact tsum_congr fun I => by rw [idealTerm, I.property]

theorem group_summable (b : ℝ) (n : ℕ) :
    Summable (fun I : {I : Ideal (𝓞 K) // absNorm I = n} => idealTerm K b I) := by
  let _ : Finite {I : Ideal (𝓞 K) // absNorm I = n} := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).to_subtype
  let _ := Fintype.ofFinite {I : Ideal (𝓞 K) // absNorm I = n}
  exact (hasSum_fintype _).summable

theorem grouped_sum {b : ℝ} (hb : 1 < b) :
    HasSum (fun n : ℕ => idealCount K n * (n:ℝ)^(-b)) (dedekind K b) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, Real.zero_rpow (by linarith : -b ≠ 0),
    mul_zero, sub_zero]
  refine ((idealSpectrum K).summable 0 hb).hasSum.congr_fun fun n => ?_
  rw [Real.rpow_def_of_pos (by positivity)]
  simp only [Spectrum.term, idealSpectrum, pow_zero, mul_one, Nat.cast_add, Nat.cast_one,
    mul_comm (-b)]

theorem ideal_sum {b : ℝ} (hb : 1 < b) : HasSum (idealTerm K b) (dedekind K b) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  have hs : Summable (idealTerm K b ∘ e) := by
    apply (summable_sigma_of_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
    exact ⟨group_summable K b, (grouped_sum K hb).summable.congr
      fun i => (group_norm K b i).symm⟩
  have h := e.summable_iff.mp hs
  rw [h.hasSum_iff, ← e.tsum_eq]
  change (∑' i, (idealTerm K b ∘ e) i) = _
  rw [hs.tsum_sigma]
  exact (tsum_congr fun n => group_norm K b n).trans (grouped_sum K hb).tsum_eq

/-- All prime ideals above a fixed rational prime. -/
def fiber (p : Nat.Primes) := IsDedekindDomain.primesOverFinset (span {(p.val:ℤ)}) (𝓞 K)

theorem span_ne (p : Nat.Primes) : span {(p.val:ℤ)} ≠ (⊥ : Ideal ℤ) := by
  rw [Ne, span_singleton_eq_bot]
  exact_mod_cast p.property.ne_zero

theorem mem_fiber {p : Nat.Primes} {I : Ideal (𝓞 K)} :
    I ∈ fiber K p ↔ I ∈ primesOver (span {(p.val:ℤ)}) (𝓞 K) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ := Int.ideal_span_isMaximal_of_prime p.val
  exact IsDedekindDomain.mem_primesOverFinset_iff (span_ne p) _

theorem prime_fiber (p : Nat.Primes) (I) (h : I ∈ fiber K p) : Prime I := by
  have H := (mem_fiber K).mp h
  exact prime_of_isPrime (ne_bot_of_mem_primesOver (span_ne p) H) H.1

theorem disjoint_fiber (p q : Nat.Primes) (hne : p ≠ q) : Disjoint (fiber K p) (fiber K q) := by
  rw [Finset.disjoint_left]
  intro I h k
  have e : span {(p.val:ℤ)} = span {(q.val:ℤ)} :=
    ((mem_fiber K).mp h).2.over.trans ((mem_fiber K).mp k).2.over.symm
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at e
  exact hne (Subtype.ext (by simpa using e))

theorem cover (I : Ideal (𝓞 K)) (hi : I ≠ 1) :
    ∃ p, ∃ P ∈ fiber K p, P ∣ I := by
  have n : absNorm I ≠ 1 := fun e => hi (by simpa using (Ideal.absNorm_eq_one_iff.mp e))
  obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd n
  obtain ⟨P,hP,e,d⟩ := exists_isMaximal_dvd_of_dvd_absNorm' hp I h
  exact ⟨⟨p,hp⟩,P,(mem_fiber K).mpr ⟨hP.isPrime,⟨e.symm⟩⟩,d⟩

def localFactor (b : ℝ) (p : Nat.Primes) :=
  (∏ I ∈ fiber K p, (1 - idealTerm K b I))⁻¹

theorem euler_product {b : ℝ} (hb : 1 < b) : HasProd (localFactor K b) (dedekind K b) := by
  have h := ideal_sum K hb
  have h₁ : idealTerm K b 1 = 1 := by simp [idealTerm]
  have hn := dedekind_pos K hb
  rw [← h.tsum_eq] at hn ⊢
  exact Sieve.grouped_product (fiber K) (prime_fiber K) (disjoint_fiber K) (cover K)
    (ideal_mul K b) h₁ h.summable hn.ne'

end PrimonParity.NumberFieldGas
