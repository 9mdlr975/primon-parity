import PrimonParity.SplittingPatterns

/-!
# Local moments and splitting data

The contribution of an inert prime to the j-th moment is 2^j times
its ordinary contribution at twice the inverse temperature. Split
primes contribute twice at the original inverse temperature.
-/

noncomputable section
open Real Set
namespace PrimonParity

def localMoment (x : ℝ) (j : ℕ) (b : ℝ) :=
  ∑' k : ℕ, 2/(2*k+1 : ℝ) * ((2*k+1 : ℝ)*log x)^j * exp (-b*((2*k+1 : ℝ)*log x))

theorem PrimeSystem.local_sum {ι : Type*} {c b : ℝ} (P : PrimeSystem ι c)
    (hb : c < b) (j : ℕ) :
    HasSum (fun i => localMoment (P.norm i) j b) (P.oddPowers.moment j b) :=
  (P.oddPowers.summable j hb).hasSum.prod_fiberwise fun i =>
    ((P.oddPowers.summable j hb).prod_factor i).hasSum

theorem PrimeSystem.join_moment {ι κ : Type*} {c b : ℝ} (P : PrimeSystem ι c)
    (Q : PrimeSystem κ c) (hb : c < b) (j : ℕ) :
    (P.join Q).oddPowers.moment j b = P.oddPowers.moment j b + Q.oddPowers.moment j b :=
  ((P.join Q).local_sum hb j).unique <| HasSum.sum (P.local_sum hb j) (Q.local_sum hb j)

theorem local_square (x : ℝ) (j : ℕ) (b : ℝ) :
    localMoment (x^2) j b = 2^j * localMoment x j (2*b) := by
  rw [localMoment, localMoment, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [log_pow, Nat.cast_ofNat, show (2*k+1:ℝ)*(2*log x) = 2*((2*k+1:ℝ)*log x) by ring,
    mul_pow, show -b*(2*((2*k+1:ℝ)*log x)) = -(2*b)*((2*k+1:ℝ)*log x) by ring]
  ring

namespace Prefix

def enumerate : ℕ ≃ Nat.Primes where
  toFun i := ⟨prime i,prime_spec i⟩
  invFun p := Nat.count Nat.Prime p
  left_inv := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime
  right_inv p := Subtype.ext <| Nat.nth_count p.property

def mode (j : ℕ) (b : ℝ) (i : ℕ) := localMoment (prime i) j b

theorem mode_sum {b : ℝ} (hb : 1 < b) (j : ℕ) :
    HasSum (mode j b) (rationalPrimes.oddPowers.moment j b) :=
  enumerate.hasSum_iff.mpr (rationalPrimes.local_sum hb j)

def oneMode (i : ℕ) : PrimeSystem Unit 0 where
  norm _ := prime i
  gt_one _ := by linarith [p_ge i]
  nonneg := le_rfl
  summable _ := (hasSum_fintype _).summable

theorem mode_eq (i j : ℕ) {b : ℝ} (hb : 0 < b) :
    mode j b i = (oneMode i).oddPowers.moment j b := by
  have h := ((oneMode i).local_sum hb j).tsum_eq
  rw [tsum_fintype,Fintype.sum_unique] at h
  exact h

theorem mode_nn (i j : ℕ) {b : ℝ} (hb : 0 < b) : 0 ≤ mode j b i := by
  rw [mode_eq _ _ hb]
  exact (oneMode i).oddPowers.moment_nn _ _

theorem mode_anti (i j : ℕ) {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    mode j b i ≤ mode j a i := by
  rw [mode_eq _ _ ha, mode_eq _ _ (ha.trans_le h)]
  exact (oneMode i).oddPowers.anti j ha (ha.trans_le h) h

theorem mode_zero_pos (i : ℕ) {b : ℝ} (h : 0 < b) : 0 < mode 0 b i := by
  rw [mode_eq i 0 h, ← (oneMode i).potential_eq h]
  exact ((oneMode i).regular h).pot_pos

theorem mode_jets (i : ℕ) {b : ℝ} (hb : 0 < b) : mode 1 b i = v i b ∧ mode 2 b i = w i b := by
  have a := (oneMode i).potential_jet hb
  have d := (oneMode i).finite_jet hb
  simp only [Fintype.sum_unique] at d
  rw [mode_eq i 1 hb, mode_eq i 2 hb,v_eq i hb,w_eq i hb, q_eq]
  exact ⟨neg_injective (a.first.unique d.first),a.second.unique d.second⟩

theorem finite_moment (k j : ℕ) {b : ℝ} (hb : 0 < b) :
    (truncation k).oddPowers.moment j b = ∑ i ∈ Finset.range k, mode j b i := by
  rw [← ((truncation k).local_sum hb j).tsum_eq, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  rfl

theorem moment_limit (j : ℕ) {b : ℝ} (hb : 1 < b) :
    Filter.Tendsto (fun k => (truncation k).oddPowers.moment j b)
      Filter.atTop (nhds (rationalPrimes.oddPowers.moment j b)) :=
  (mode_sum hb j).tendsto_sum_nat.congr fun k => (finite_moment k j (zero_lt_one.trans hb)).symm

end Prefix
end PrimonParity
