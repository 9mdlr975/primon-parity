import PrimonParity.ThresholdComparison

/-!
# Checking adjacent inverse thresholds for the short prefixes

For k below ten, a single dyadic temperature separates each pair of
roots. For 10 ≤ k < 128 the established grid values enclose the root
and bound the effect of including the next mode.
-/

namespace PrimonParity.Prefix.Cache
open Fixed

def Data.testBox (x : Data) := (one+x.m*x.m)*(x.v*x.v) - (one-x.m*x.m)*x.w

theorem Data.Valid.score {x : Data} {k : ℕ} {b : ℝ} (e : x.Valid k b) :
    Holds x.testBox (Prefix.score k b) :=
  ((Holds.one.add e.m.square).mul e.v.square).sub ((Holds.one.sub e.m.square).mul e.w)

def sep (xs : List ℕ) (k : ℕ) :=
  (eval xs k).testBox.pos && (eval xs (k+1)).testBox.negative

theorem separate {t k n : ℕ} {xs : List ℕ} (h : ValidRow t xs n) (hk : 2 ≤ k) (hn : k < n)
    (e : sep xs k = true) : β (k+1) < β k := by
  rw [sep,Bool.and_eq_true] at e
  exact (beta_lt (by omega) (arg_pos h.2.1) ((eval_valid h hn).score.negative e.2)).trans
    (beta_gt hk ((eval_valid h hn.le).score.pos e.1))

open ColdGrid in
theorem small_step (k : ℕ) (h : 2 ≤ k) (g : k < 10) : β (k+1) < β k := by
  interval_cases k
  · exact separate ok624 h (by decide) (by decide +kernel)
  · exact separate ok580 h (by decide) (by decide +kernel)
  · exact separate ok556 h (by decide) (by decide +kernel)
  · exact separate ok540 h (by decide) (by decide +kernel)
  · exact separate ok528 h (by decide) (by decide +kernel)
  · exact separate ok520 h (by decide) (by decide +kernel)
  · exact separate ok512 h (by decide) (by decide +kernel)
  · exact separate ok508 h (by decide) (by decide +kernel)

def checkStep (xs ys : List ℕ) (k : ℕ) :=
  let l := eval xs k
  let r := eval ys k
  let m := r.m*r.m
  let v := (eval xs (k+1)).v
  l.testBox.pos && r.testBox.negative &&
    ((one-m)*energy k - (one+m)*v.scale 2).pos

theorem step_valid {t u k n : ℕ} {xs ys : List ℕ}
    (x : ValidRow t xs n) (y : ValidRow u ys n) (hk : 2 ≤ k) (hn : k < n)
    (e : checkStep xs ys k = true) : β (k+1) < β k := by
  simp only [checkStep,Bool.and_eq_true] at e
  have l := eval_valid x hn.le
  have r := eval_valid y hn.le
  have v := eval_valid x hn
  have p := beta_gt hk (l.score.pos e.1.1)
  have q := beta_lt hk (arg_pos y.2.1) (r.score.negative e.1.2)
  have d := sub_pos.mp ((((Holds.one.sub r.m.square).mul (energy_valid (hn.trans_le x.1))).sub
    ((Holds.one.add r.m.square).mul v.v.scale₂)).pos e.2)
  have h₀ := (beta_spec hk).2.above
  have m := pow_le_pow_left₀ (mass_pos (by omega : 0 < k) h₀).le
    (mass_mono (by omega) h₀ q.le) 2
  apply step_of_margin hk
  exact (mul_le_mul (add_le_add_right m _)
    (mul_le_mul_of_nonneg_left (V_anti (k+1) (arg_pos x.2.1) p.le) (by norm_num))
    (mul_nonneg (by norm_num) (V_pos (by omega) h₀).le) (by positivity)).trans
    (d.le.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left m _) (E_pos _).le))

def batch (xs ys : List ℕ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => batch xs ys a n && checkStep xs ys (a+n)

theorem batch_valid {t u n a l : ℕ} {xs ys : List ℕ} (x : ValidRow t xs n) (y : ValidRow u ys n)
    (ha : 2 ≤ a) (hn : a+l ≤ n) (h : batch xs ys a l = true) :
    ∀ k, a ≤ k → k < a+l → β (k+1) < β k := by
  induction l with
  | zero => intro k hk hl; omega
  | succ l ih =>
    intro k hk hl
    rw [batch,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (by omega : k ≤ a+l) with e|f
    · subst k
      exact step_valid x y (by omega) (by omega) h.2
    · exact ih (by omega) h.1 _ hk f

theorem middle_step₁ : ∀ k, 10 ≤ k → k < 21 → β (k+1) < β k :=
  batch_valid (a := 10) (l := 11) ColdGrid.ok480 ColdGrid.ok512 (by decide) (by decide)
    (by decide +kernel)

theorem middle_step₂ : ∀ k, 21 ≤ k → k < 128 → β (k+1) < β k :=
  batch_valid (a := 21) (l := 107) MiddleGrid.ok445 MiddleGrid.ok480 (by decide) (by decide)
    (by decide +kernel)

end PrimonParity.Prefix.Cache
