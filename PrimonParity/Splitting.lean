import PrimonParity.QuadraticOrder
import PrimonParity.RealCharacter

/-!
# Local factors at every prime, including the ramified primes

Kummer–Dedekind identifies the prime ideals with the distinct monic
irreducible factors modulo p. Their degrees give exactly the exponents
in the Euler product.
-/

noncomputable section
open NumberField Ideal Polynomial UniqueFactorizationMonoid
namespace PrimonParity.Radicand
open NumberFieldGas

variable (D : Radicand)

theorem local_polynomial (p : Nat.Primes) [Fact p.val.Prime] (b : ℝ) :
    localFactor D.K b p =
      (∏ Q ∈ RingOfIntegers.monicFactorsMod D.theta p.val,
        (1 - rationalPrimes.q b p ^ Q.natDegree))⁻¹ := by
  have h : ¬ p.val ∣ RingOfIntegers.exponent D.theta := by
    rw [D.exponent_one]
    exact p.property.not_dvd_one
  let E := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod h).symm
  let e : RingOfIntegers.monicFactorsMod D.theta p.val ≃ ↥(fiber D.K p) :=
    E.trans (Equiv.subtypeEquivRight fun _ => (mem_fiber D.K).symm)
  unfold localFactor
  congr 1
  rw [← Finset.prod_coe_sort (fiber D.K p),
    ← Finset.prod_coe_sort (RingOfIntegers.monicFactorsMod D.theta p.val)]
  symm
  apply Fintype.prod_equiv e
  intro Q
  let P : Ideal (𝓞 D.K) := (E Q).val
  let _ : P.IsPrime := (E Q).property.1
  let _ : P.LiesOver (span {(p.val : ℤ)}) := (E Q).property.2
  have w : P.inertiaDeg ℤ = Q.val.natDegree :=
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' h Q.property
  have u := Ideal.natAbs_pow_inertiaDeg (p.val : ℤ) P
  rw [w, Int.natAbs_natCast] at u
  change 1 - ((p.val:ℝ)^(-b))^Q.val.natDegree = 1 - (absNorm P : ℝ)^(-b)
  rw [← u, Nat.cast_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), mul_comm (-b),
    Real.rpow_natCast_mul (Nat.cast_nonneg _)]

def modFactors (p : ℕ) [Fact p.Prime] (d : ZMod p) : Finset (Polynomial (ZMod p)) :=
  (normalizedFactors (X^2 - C d)).toFinset

theorem mod_factors (p : ℕ) [Fact p.Prime] :
    RingOfIntegers.monicFactorsMod D.theta p = modFactors p D.d := by
  unfold RingOfIntegers.monicFactorsMod modFactors
  rw [minpoly_theta, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rfl

private theorem mod_factors_square {p : ℕ} [Fact p.Prime] (r : ZMod p) :
    modFactors p (r*r) = {X-C r, X-C (-r)} := by
  have e : X^2 - C (r*r) = (X-C r)*(X-C (-r)) := by
    rw [map_mul, map_neg]
    ring
  rw [modFactors, e, normalizedFactors_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    normalizedFactors_irreducible (irreducible_X_sub_C _),
    normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C _).normalize_eq_self, (monic_X_sub_C _).normalize_eq_self,
    Multiset.toFinset_add]
  simp

private theorem mod_factors_nonsquare {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (h : ¬IsSquare d) : modFactors p d = {X^2 - C d} := by
  have ir := X_pow_sub_C_irreducible_of_prime Nat.prime_two
    (a := d) (fun r e => h ⟨r, by rw [← e, sq]⟩)
  rw [modFactors, normalizedFactors_irreducible ir,
    (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).normalize_eq_self]
  simp

private theorem product_two (d : ZMod 2) (t : ℝ) :
    ∏ Q ∈ modFactors 2 d, (1-t^Q.natDegree) = 1-t := by
  have e : d = d*d := by revert d; decide
  have f : -d = d := by revert d; decide
  rw [show modFactors 2 d = _ from e.symm ▸ mod_factors_square d, f]
  simp

private theorem product_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (d : ℤ) (t : ℝ) :
    ∏ Q ∈ modFactors p d, (1-t^Q.natDegree) = (1-t)*(1-(legendreSym p d : ℝ)*t) := by
  by_cases hz : (d:ZMod p) = 0
  · have e := mod_factors_square (0 : ZMod p)
    simp only [zero_mul, neg_zero, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at e
    rw [hz, e, (legendreSym.eq_zero_iff _ _).mpr hz]
    simp
  by_cases h : IsSquare (d:ZMod p)
  · rw [(legendreSym.eq_one_iff p hz).mpr h]
    obtain ⟨r,hr⟩ := h
    have er : r ≠ 0 := by intro e; apply hz; rw [hr, e, zero_mul]
    have h₂ : (2:ZMod p) ≠ 0 := by
      have n : ¬p ∣ 2 := fun e => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp e)
      exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr n
    have ne : X-C r ≠ X-C (-r) := by
      intro h'
      have e := C_inj.mp (sub_right_injective h')
      exact (mul_ne_zero h₂ er) (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact e)
    rw [hr, mod_factors_square, Finset.prod_pair ne]
    simp
  · rw [mod_factors_nonsquare h, Finset.prod_singleton,
      natDegree_X_pow_sub_C, (legendreSym.eq_neg_one_iff p).mpr h]
    push_cast
    ring

/-- The required splitting rule for a quadratic symbol. -/
structure SplitsBy (D : Radicand) (S : QuadraticSymbol) : Prop where
  at_two : S.χ 2 = 0
  odd : ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → S.χ p = legendreSym p D.d

theorem factor {S : QuadraticSymbol} (h : D.SplitsBy S) (b : ℝ) (p : Nat.Primes) :
    localFactor D.K b p = (1-rationalPrimes.q b p)⁻¹ *
      (1 - (S.χ p : ℝ)*rationalPrimes.q b p)⁻¹ := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  rw [D.local_polynomial p b, D.mod_factors, ← mul_inv]
  congr 1
  let t := rationalPrimes.q b p
  suffices ∀ q : ℕ, ∀ [Fact q.Prime], (∏ Q ∈ modFactors q D.d, (1-t^Q.natDegree)) =
      (1-t) * (1-(S.χ q : ℝ)*t) from this p.val
  intro q _hq
  by_cases e : q = 2
  · subst q
    rw [product_two, h.at_two]
    simp
  · rw [h.odd q e]
    exact product_odd e D.d t

theorem zeta_eq {S : QuadraticSymbol} (h : D.SplitsBy S) {b : ℝ} (hb : 1 < b) :
    dedekind D.K b = S.gas.Z b := by
  rw [S.factor hb]
  exact (euler_product D.K hb).unique
    (((rationalPrimes.boson_product hb).mul (S.product hb)).congr_fun (D.factor h b))

theorem gaussian_splitting : gaussian.SplitsBy gaussianSymbol :=
  ⟨by decide +kernel, fun _ _ h => (legendreSym.at_neg_one h).symm⟩

theorem real838_splitting : real838.SplitsBy RealQuadratic.symbol :=
  ⟨RealQuadratic.at_two, fun p _ h => RealQuadratic.splitting p h⟩

end PrimonParity.Radicand
