import PrimonParity.ThresholdLimit

/-!
# A comparison principle for adding one prime

At a zero of the shorter prefix, adding a mode of sufficiently large
energy forces the longer prefix to be strictly negative. An estimate
using the complete rational spectrum works for every k ≥ 128.
-/

noncomputable section
open Real Filter Topology PrimonParity.Fixed
namespace PrimonParity.Prefix
open Cache

variable {k : ℕ} {b : ℝ}

theorem beta_gt (hk : 2 ≤ k) (h : 0 < score k b) : b < β k := by
  have d := (beta_spec hk).2
  rcases lt_trichotomy b (β k) with g|e|g
  · exact g
  · exact (h.ne' (e ▸ d.zero)).elim
  · exact (h.not_ge (d.cold g).le).elim

theorem beta_lt (hk : 2 ≤ k) (hb : 0 < b) (h : score k b < 0) : β k < b := by
  have d := (beta_spec hk).2
  rcases lt_trichotomy b (β k) with g|e|g
  · exact (h.not_ge (d.hot hb g).le).elim
  · exact (h.ne (e ▸ d.zero)).elim
  · exact g

def margin (k : ℕ) (b : ℝ) :=
  (1+mass k b^2) * (2 * V (k+1) b) ≤ (1-mass k b^2) * E k

theorem advance (hk : 2 ≤ k) (hb : 0 < b) (h : margin k b) : score (k+1) b < score k b := by
  have u := pow_le_pow_left₀ (mass_pos (by omega : 0 < k+1) hb).le
    (mass_anti (by omega : 0 < k) hb (Nat.le_succ k)) 2
  refine lt_of_le_of_lt (show score (k+1) b ≤
    indicator (mass k b) (V (k+1) b) (W (k+1) b) from ?_) ?_
  · exact sub_le_sub (mul_le_mul_of_nonneg_right (add_le_add_right u 1) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (sub_le_sub_left u _) (W_pos (by omega) hb).le)
  have e : V (k+1) b = V k b + v k b := Finset.sum_range_succ _ _
  have d : W (k+1) b = W k b + w k b := Finset.sum_range_succ _ _
  have g := sub_pos.mpr (pow_lt_one₀ (mass_pos (by omega : 0 < k) hb).le
    (mass_lt (by omega) hb) (show (2:ℕ) ≠ 0 by decide))
  have l : (1+mass k b^2) * (V (k+1) b + V k b) < (1-mass k b^2) * rate k b :=
    (mul_lt_mul_of_pos_left (by linarith [v_pos k hb] : V (k+1) b + V k b < 2*V (k+1) b)
      (by positivity : 0 < 1+mass k b^2)).trans_le
        (h.trans (mul_le_mul_of_nonneg_left (rate_ge k hb) g.le))
  unfold score indicator
  rw [e,d,w]
  rw [e] at l
  linarith only [mul_lt_mul_of_pos_right l (v_pos k hb)]

theorem step_of_margin (hk : 2 ≤ k) (h : margin k (β k)) : β (k+1) < β k := by
  have e := (beta_spec hk).2
  exact beta_lt (by omega) e.above ((advance hk e.above h).trans_eq e.zero)

private theorem after128 {k : ℕ} (hk : 128 ≤ k) : 6.5 ≤ E k := by
  have d : Holds (Box.point (65*(Fixed.S/10))) 6.5 := by norm_num [Box.point,Holds,Fixed.S,den]
  have e := energy_valid (by decide : 128 < 192)
  have g : (Cache.energy 128 - Box.point (65*(Fixed.S/10))).pos = true := by decide +kernel
  exact (sub_pos.mp ((e.sub d).pos g)).le.trans (E_mono.monotone hk)

private theorem bound426 :
    (1 + q 0 (213/128)^2) * rationalPrimes.oddPowers.moment 1 (213/128) <
      6.5 * q 0 (213/128) := by
  have h : Holds (point 426) (213/128) := by
    have t := point_ok 426
    rwa [show arg 426 = 213/128 by norm_num [arg]] at t
  have a := rational_valid h (by norm_num) (by decide +kernel)
  have e := (data_ok h (by norm_num) (by decide +kernel) (by decide : 0 < 25)
    (by decide) .two).v
  have u : (Model.data .two (213/128)).v = q 0 (213/128) := by
    simp [q,E,prime,Model.data,Family.value,Euler.atom]
  rw [u] at e
  have f := a.d.neg
  simp only [Spectrum.jet3,neg_neg] at f
  have d : Holds (Box.point (65*(Fixed.S/10))) 6.5 := by norm_num [Box.point,Holds,Fixed.S,den]
  exact sub_pos.mp (((d.mul e).sub ((Holds.one.add e.square).mul f)).pos (by decide +kernel))

theorem large_margin (hk : 128 ≤ k) (hb : 213/128 ≤ b) : margin k b := by
  have p : 0 < b := by linarith
  have v := V_pos (show 0 < k+1 by omega) p
  have h := ratio_algebra (q_pos 0 b) (single_bias p)
    (scaled_full (k+1) (by norm_num : (1:ℝ) < 213/128) hb bound426)
  have g := pow_le_pow_left₀ (mass_pos (by omega : 0 < k) p).le
    (mass_anti zero_lt_one p (show 1 ≤ k by omega)) 2
  have u := sub_pos.mpr (pow_lt_one₀ (mass_pos (by omega : 0 < k) p).le
    (mass_lt (by omega) p) (show (2:ℕ) ≠ 0 by decide))
  rw [margin,two_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add_right g _) (add_nonneg v.le v.le)).trans
    (h.trans (mul_le_mul (sub_le_sub_left g _) (after128 hk) (by norm_num) u.le))

theorem beta_large (hk : 128 ≤ k) : 213/128 < β k := by
  have h : 213/128 < fullβ := lt_trans (by norm_num [Model.lower]) full_spec.1.1
  obtain ⟨m,hm,hmk⟩ := ((beta_limit.eventually (lt_mem_nhds h)).and
    (eventually_ge_atTop k)).exists
  have back (m : ℕ) (hkm : k ≤ m) (g : 213/128 < β m) : 213/128 < β k := by
    induction m, hkm using Nat.le_induction with
    | base => exact g
    | succ n hn ih =>
      have p := beta_spec (show 2 ≤ n+1 by omega)
      have h₀ : (0:ℝ) < 213/128 := by norm_num
      exact ih (beta_gt (by omega) ((p.2.hot h₀ g).trans
        (advance (by omega) h₀ (large_margin (hk.trans hn) le_rfl))))
  exact back m hmk hm

theorem step_large (hk : 128 ≤ k) : β (k+1) < β k :=
  step_of_margin (by omega) (large_margin hk (beta_large hk).le)

end PrimonParity.Prefix
