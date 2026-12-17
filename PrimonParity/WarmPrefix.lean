import PrimonParity.WarmGrid
import PrimonParity.PoleVariance

/-!
# The warm side of every finite prime prefix

The rational witnesses in the first fifteen modes bootstrap the
factorial estimate for arbitrary prefix length.
-/

namespace PrimonParity.Prefix
open Fixed Cache Cache.WarmGrid

private def stepsBox : ℕ → Box
  | 0 => Box.integer 1
  | k+1 => (stepsBox k).add ((Cache.energy k).divNat (Cache.p k - 1))

private theorem steps_valid (k) (hk : k ≤ 192) : Holds (stepsBox k) (S k) := by
  induction k with
  | zero => simpa [S,stepsBox] using Holds.one
  | succ k ih =>
    rw [stepsBox,S_succ,p_eq hk]
    have h := (prime_spec k).one_lt
    have d := (energy_valid hk).divNat (Nat.sub_pos_of_lt h)
    rw [Nat.cast_sub h.le, Nat.cast_one] at d
    exact (ih (by omega)).add d

private theorem check_steps : (stepsBox 15).hi * 100 < Fixed.S * 455 := by decide +kernel

private theorem first_speed : Fixed.S * 5 < (Cache.eval x256 15).v.lo := by decide +kernel

private theorem quarter_speed : Fixed.S * 34 < 10 * (Cache.eval x320 15).v.lo := by decide +kernel

theorem start : Start := by
  constructor
  · rw [← p_eq (by decide : 15 < 192)]
    decide +kernel
  · have h : ((stepsBox 15).hi : ℝ) * 100 < (den:ℝ)*455 := by
      exact_mod_cast check_steps
    apply le_of_mul_le_mul_left _ den_real
    linarith only [h,(steps_valid 15 (by decide)).2]
  · have h : (den:ℝ)*5 < ((Cache.eval x256 15).v.lo : ℝ) := by exact_mod_cast first_speed
    have v := (eval_valid ok256 le_rfl).v.1
    rw [show arg 256 = 1 by norm_num [arg]] at v
    exact le_of_mul_le_mul_left (h.le.trans v) den_real
  · have h : (den:ℝ)*34 < 10*((Cache.eval x320 15).v.lo : ℝ) := by exact_mod_cast quarter_speed
    have v := (eval_valid ok320 le_rfl).v.1
    rw [show arg 320 = 1.25 by norm_num [arg]] at v
    apply le_of_mul_le_mul_left _ den_real
    linarith only [v,h]

private def smallHot (k : ℕ) :=
  ((Cache.eval x256 k).v - (sample (k-1) (fetch x256 (k-1))).decay).pos

private theorem check_hot (k : ℕ) (h : 2 ≤ k) (hk : k < 15) : smallHot k = true := by
  interval_cases k <;> decide +kernel

theorem hot {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) : 0 < score k b := by
  refine hot_of_rate (by omega : 0 < k) ?_ hb hu
  intro i hi
  rcases lt_or_ge k 15 with l|g
  · have v := (eval_valid ok256 l.le).v
    have a := (sample_valid ok256 (show k-1 < 15 by omega)).decay
    have d := sub_pos.mp ((v.sub a).pos (check_hot k hk l))
    rw [show arg 256 = 1 by norm_num [arg]] at d
    exact lt_of_le_of_lt (rate_mono zero_lt_one (show i ≤ k-1 by omega)) d
  · exact (max_rate hk le_rfl hi).trans_lt (start.large g)

theorem warm {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : 1 < b) (hu : b ≤ 1.25) : safe k b := by
  rcases le_total k 15 with l|g
  · exact (WarmGrid.finite (b := b) (by norm_num [arg]; exact hb.le)
      (by norm_num [arg]; linarith) hk l).1
  · exact Or.inl (start.transverse_near g hb hu)

end PrimonParity.Prefix
