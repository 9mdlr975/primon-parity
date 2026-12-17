import PrimonParity.CharacterCache
import PrimonParity.MultiReversal

/-!
# Three crossings for the discriminant 3352 Euler spectrum

The sign checks include the infinite tails of both Dirichlet series.
-/

namespace PrimonParity.RealQuadratic
open Fixed Set

def argument (i : ℕ) : Box := Box.point ((S/8) * sample i)

def scoreBox (i : ℕ) : Box :=
  let a := (left .rational (argument i) 25).times (fullJet sums (i+1)).dilate
  let t := fullJet sums i
  let b := (right .rational (argument i) 25).times (t.times t)
  a.num b

private theorem argument_valid (i : ℕ) : Holds (argument i) ((sample i:ℝ) / 8) := by
  simp only [Holds, argument, Box.point, Int.cast_mul, Int.cast_natCast,
    show (↑(S/8) : ℝ) = (den:ℝ)/8 by norm_num [S,den]]
  constructor <;> exact le_of_eq (by ring)

theorem score_valid {i : ℕ} (hi : i+1 < 8) (hs : 8 < sample i)
    (eq : sample (i+1) = 2*sample i) (ok : allowed (argument i) 25 = true) :
    Holds (scoreBox i) (Jet.num (symbol.A ((sample i:ℝ)/8)) (symbol.B ((sample i:ℝ)/8))) := by
  have h : 1 < (sample i:ℝ)/8 := by rw [one_lt_div (by norm_num)]; exact_mod_cast hs
  have E : (sample (i+1):ℝ)/8 = 2 * ((sample i:ℝ)/8) := by rw [eq]; push_cast; ring
  have z := sums_ok.covers (show i < 8 by omega) h
  have t := sums_ok.covers hi (by rw [E]; linarith)
  rw [E] at t
  obtain ⟨a,b⟩ := pair_ok .rational (argument_valid i) h.le ok
  exact (a.times t.dilate).num (b.times (z.times z))

private theorem check_pos {i : ℕ} (hi : i+1 < 8) (hs : 8 < sample i)
    (eq : sample (i+1) = 2*sample i) (ok : allowed (argument i) 25 = true)
    (pass : (scoreBox i).pos = true) (a : Statistics) :
    0 < deltaC (sectors symbol.gas.Z a) ((sample i:ℝ)/8) := by
  have h : 1 < (sample i:ℝ)/8 := by rw [one_lt_div (by norm_num)]; exact_mod_cast hs
  rw [← sign_eq_one_iff, symbol.chart.sign h (zero_lt_one.trans h), sign_eq_one_iff]
  exact (score_valid hi hs eq ok).pos pass

private theorem check_neg {i : ℕ} (hi : i+1 < 8) (hs : 8 < sample i)
    (eq : sample (i+1) = 2*sample i) (ok : allowed (argument i) 25 = true)
    (pass : (scoreBox i).negative = true) (a : Statistics) :
    deltaC (sectors symbol.gas.Z a) ((sample i:ℝ)/8) < 0 := by
  have h : 1 < (sample i:ℝ)/8 := by rw [one_lt_div (by norm_num)]; exact_mod_cast hs
  rw [← sign_eq_neg_one_iff, symbol.chart.sign h (zero_lt_one.trans h), sign_eq_neg_one_iff]
  exact (score_valid hi hs eq ok).negative pass

theorem first_sign (a : Statistics) : 0 < deltaC (sectors symbol.gas.Z a) (9/8) := by
  simpa only [sample, Nat.cast_ofNat] using
    check_pos (i := 0) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) a

theorem second_sign (a : Statistics) : deltaC (sectors symbol.gas.Z a) (7/4) < 0 := by
  have h := check_neg (i := 2) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) a
  rw [show (sample 2:ℝ)/8 = 7/4 by norm_num [sample]] at h
  exact h

theorem third_sign (a : Statistics) : 0 < deltaC (sectors symbol.gas.Z a) (19/8) := by
  simpa only [sample, Nat.cast_ofNat] using
    check_pos (i := 4) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) a

theorem fourth_sign (a : Statistics) : deltaC (sectors symbol.gas.Z a) 4 < 0 := by
  have h := check_neg (i := 6) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) a
  rw [show (sample 6:ℝ)/8 = 4 by norm_num [sample]] at h
  exact h

theorem three (a : Statistics) : ThreeReversals (deltaC (sectors symbol.gas.Z a)) :=
  three_of_signs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((symbol.gas.continuous_deltaC a).mono fun _ h => lt_of_lt_of_le (by norm_num) h.1)
    (first_sign a) (second_sign a) (third_sign a) (fourth_sign a)

end PrimonParity.RealQuadratic
