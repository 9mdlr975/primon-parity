import PrimonParity.Discriminants

/-!
# Reduced progressions of fields with arbitrarily many reversals

The strict inequalities forcing any finite number of windows depend
only on a finite initial splitting pattern. Consequently a whole
reduced residue class of prime parameters has the prescribed behaviour.
-/

noncomputable section
open Set Filter Topology NumberField
namespace PrimonParity.RealFamily
open Prefix Selection

def modulus (k : ℕ) := 4 * ∏ i ∈ Finset.Ico 1 k, prime i

theorem modulus_pos (k : ℕ) : 0 < modulus k :=
  Nat.mul_pos (by decide) (Finset.prod_pos fun i _ => (prime_spec i).pos)

theorem congruent {k : ℕ} {P Q : Parameter} (e : P.p ≡ Q.p [MOD modulus k])
    (i : ℕ) (hi : i < k) : profile P i = profile Q i := by
  rcases Nat.eq_zero_or_pos i with rfl|h
  · rw [profile,profile,prime,Nat.nth_prime_zero_eq_two,P.splits.at_two,Q.splits.at_two]
  let _ : Fact (prime i).Prime := ⟨prime_spec i⟩
  have h₀ : prime i ≠ 2 := by
    have H := ordered h
    simpa only [prime,Nat.nth_prime_zero_eq_two] using H.ne'
  have d : prime i ∣ modulus k :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem prime (Finset.mem_Ico.mpr ⟨h,hi⟩)) 4
  have c := (ZMod.natCast_eq_natCast_iff P.p Q.p (prime i)).mpr (e.of_dvd d)
  rw [profile,profile,P.splits.odd _ h₀,Q.splits.odd _ h₀]
  change legendreSym (prime i) (2*↑P.p) = legendreSym (prime i) (2*↑Q.p)
  simp only [legendreSym,Int.cast_mul,Int.cast_natCast,c]

/-- A finite initial choice forces all of the specified crossings. -/
theorem finite_forcing (n : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ (s : Mask) (k : ℕ), ∀ P : Parameter, (∀ i < k, profile P i = pattern s i) →
      ∀ σ, AtLeastReversals (deltaC (sectors (dedekind P.K) σ)) n a := by
  obtain ⟨s,h⟩ := recurrent_pattern
  refine ⟨s,?_⟩
  by_contra! g
  choose P e σ bad using g
  have t : Tendsto (fun j => profile (P j)) atTop (𝓝 (pattern s)) := by
    rw [tendsto_pi_nhds]
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with k hk using (e k i hk).symm
  obtain ⟨k,hk⟩ := (realize h t n ha).exists
  exact bad k (hk (σ k))

/-- Every prime in one reduced residue class gives a totally real quadratic
field of discriminant 8p with n disjoint reversals inside 1 < β < a. -/
theorem progression (n : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ r m : ℕ, 0 < m ∧ r.Coprime m ∧ {p | Nat.Prime p ∧ p ≡ r [MOD m]}.Infinite ∧
      ∀ p : ℕ, p.Prime → p ≡ r [MOD m] → ∃ P : Parameter,
        P.p = p ∧ Module.finrank ℚ P.K = 2 ∧ IsTotallyReal P.K ∧
        NumberField.discr P.K = 8*(p:ℤ) ∧
        ∀ σ, AtLeastReversals (deltaC (sectors (dedekind P.K) σ)) n a := by
  obtain ⟨s,k,h⟩ := finite_forcing n ha
  obtain ⟨Q,hQ,e⟩ := prescribe s k (modulus k)
  have H := modulus_pos k
  have cop := Q.isPrime.coprime_iff_not_dvd.mpr (fun d => hQ.not_ge (Nat.le_of_dvd H d))
  refine ⟨Q.p,modulus k,H,cop,Nat.infinite_setOfPred_prime_and_modEq H.ne' cop,?_⟩
  intro p hp he
  have c : p%4 = 3 := (he.of_dvd (show 4 ∣ modulus k by unfold modulus; exact dvd_mul_right ..)).trans
    (show Q.p ≡ 3 [MOD 4] from Q.residue)
  let P : Parameter := ⟨p,hp,c⟩
  exact ⟨P,rfl,P.rad.degree,P.rad.totallyReal P.positive,P.discriminant,
    h P (fun i hi => (congruent (P := P) (Q := Q) he i hi).trans (e i hi))⟩

end PrimonParity.RealFamily
