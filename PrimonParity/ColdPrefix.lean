import PrimonParity.PrefixChecks

/-!
# Uniform cold bounds for prime prefixes

From 15/8 onwards, every mode after the 32nd contributes enough second
moment to preserve a negative sign. From 4 onwards, a single pair of
levels suffices for every truncation containing 2 and 3.
-/

noncomputable section
open Real PrimonParity.Fixed
namespace PrimonParity.Prefix
open Cache

private theorem full_floor (i : Nat.Primes) : 2 ≤ rationalPrimes.norm i := by
  change (2:ℝ) ≤ i.val
  exact_mod_cast i.property.two_le

private theorem prefix_floor_two {k : ℕ} (i : Fin k) : 2 ≤ (truncation k).norm i := p_ge i

theorem beyond_four {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (hb : 4 ≤ b) : score k b < 0 := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  let _ : Nonempty (Fin k) := ⟨i⟩
  let P := truncation k
  have hi : P.norm i = 2 := by norm_num [P, i, truncation]
  have hj : P.norm j = 3 := by norm_num [P, j, truncation]
  have ne : ((i,0) : Fin k × ℕ) ≠ (j,0) := by
    intro e
    have h := congrArg (fun z => P.norm z.1) e
    simp only [hi,hj] at h
    norm_num at h
  rw [← sign_eq_neg_one_iff, ← sign (by omega : 0 < k) (by linarith : 0 < b) .boson,
    sign_eq_neg_one_iff]
  refine P.cold_tail (by norm_num : (0:ℝ) < 4) hb
    (P.level_floor prefix_floor_two) ne ?_ ?_ .boson
  · rw [P.initial_level, P.initial_level,hi,hj,← log_mul (by norm_num) (by norm_num),
      show 4*log 2 = log ((2:ℝ)^4) by rw [log_pow]; norm_num]
    exact log_le_log (by norm_num) (by norm_num)
  rw [P.initial_term,P.initial_term,P.initial_level,P.initial_level,hi,hj]
  have H := rationalPrimes.cutoff_bound (M := .rational) rfl 22 (by decide +kernel)
  have p := mul_le_mul (moment_le k (by norm_num : (1:ℝ)<4) 0)
    (moment_le k (by norm_num : (1:ℝ)<4) 1) (P.oddPowers.moment_nn _ _)
    (rationalPrimes.oddPowers.moment_nn _ _)
  have g := Fixed.log_gap (q := 3) (n := 4) (by decide) (by decide +kernel)
  push_cast at H g
  refine (pow_lt_pow_left₀ (p.trans_lt H) (mul_nonneg (P.oddPowers.moment_nn _ _)
    (P.oddPowers.moment_nn _ _)) (by decide : 2 ≠ 0)).trans_le ?_
  exact le_trans (by norm_num : ((22:ℝ)/1000)^2 ≤ 2/2^4*(2/3^4)*(4/10)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) g.le _) (by norm_num))

private theorem after32 : 4.9 ≤ E 32 := by
  have e : prime 32 = 137 := (p_eq (by decide : 32 < 192)).symm.trans (by decide +kernel)
  rw [E,e]
  have g := (log_bounds (n := 137) (by decide)).1
  have l : 49 * den < 10 * logLo 137 := by decide +kernel
  have l' : 49 * (den:ℝ) < 10 * logLo 137 := by exact_mod_cast l
  have r : (49:ℝ) * den < 10 * ((den:ℝ) * log (↑(137:ℕ):ℝ)) :=
    l'.trans_le (mul_le_mul_of_nonneg_left g (by norm_num))
  rw [mul_comm (49:ℝ), mul_left_comm (10:ℝ)] at r
  have t := lt_of_mul_lt_mul_left r den_real.le
  rw [show (4.9:ℝ) = 49/10 by norm_num,div_le_iff₀ (by norm_num),mul_comm]
  exact t.le

private theorem at_cutoff :
    (1 + q 0 (15/8)^2) * rationalPrimes.oddPowers.moment 1 (15/8) < 4.9 * q 0 (15/8) := by
  have h : Holds (point 480) (15/8) := by
    have t := point_ok 480
    rwa [show arg 480 = 15/8 by norm_num [arg]] at t
  have a := rational_valid h (by norm_num) (by decide +kernel)
  have e := (data_ok h (by norm_num) (by decide +kernel) (by decide : 0 < 25)
    (by decide) .two).v
  have u : (Model.data .two (15/8)).v = q 0 (15/8) := by
    simp [q, E, prime, Model.data, Family.value, Euler.atom]
  rw [u] at e
  have f := a.d.neg
  simp only [Spectrum.jet3,neg_neg] at f
  have d : Holds (Box.point (49*(Fixed.S/10))) 4.9 := by
    norm_num [Holds,Box.point,Fixed.S,den]
  exact sub_pos.mp (((d.mul e).sub ((Holds.one.add e.square).mul f)).pos (by decide +kernel))

theorem scaled_full (k : ℕ) {c L b : ℝ} (hc : 1 < c) (hb : c ≤ b)
    (h : (1 + q 0 c^2) * rationalPrimes.oddPowers.moment 1 c < L * q 0 c) :
    (1 + q 0 b^2) * V k b ≤ L * q 0 b := by
  let t := exp (-(b-c)*log 2)
  have t₀ : 0 < t := exp_pos _
  have t₁ : t ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith) (log_nonneg (by norm_num)))
  have e : q 0 b = t * q 0 c := by
    unfold t
    simp only [q,E,prime,Nat.nth_prime_zero_eq_two,Nat.cast_ofNat, ← exp_add]
    congr 1
    ring
  have d := rationalPrimes.oddPowers.moment_decay hc
    hb (rationalPrimes.level_floor full_floor) 1
  have u : V k b ≤ t * rationalPrimes.oddPowers.moment 1 c := by
    rw [V_eq _ (by linarith : 0 < b)]
    exact (moment_le k (by linarith : 1 < b) 1).trans d
  have v : 0 ≤ V k b := by
    rw [V_eq _ (by linarith : 0 < b)]
    exact (truncation k).oddPowers.moment_nn _ _
  have r : q 0 b ≤ q 0 c := by rw [e]; exact mul_le_of_le_one_left (q_pos ..).le t₁
  refine (mul_le_mul (add_le_add_right (pow_le_pow_left₀ (q_pos ..).le r 2) 1) u v (by positivity)).trans ?_
  rw [e, mul_left_comm, mul_left_comm L]
  exact mul_le_mul_of_nonneg_left h.le t₀.le

private theorem W_growth {b : ℝ} (hb : 0 < b) {k : ℕ} (hk : 32 ≤ k) :
    4.9 * (V k b - V 32 b) ≤ W k b - W 32 b := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have A := (after32.trans (E_mono.monotone h)).trans (rate_ge k hb)
    have e : 4.9 * v k b ≤ w k b := (mul_le_mul_of_nonneg_right A (v_pos _ hb).le).trans_eq
      (mul_comm ..)
    have u : V (k+1) b = V k b + v k b := Finset.sum_range_succ _ _
    have t : W (k+1) b = W k b + w k b := Finset.sum_range_succ _ _
    rw [u, t]
    linarith only [ih,e]

theorem single_bias {b : ℝ} (hb : 0 < b) :
    mass 1 b = (1-q 0 b)/(1+q 0 b) := by simp [mass_product _ hb, bias]

theorem ratio_algebra {x y V L : ℝ} (h : 0 < x) (e : y = (1-x)/(1+x))
    (k : (1+x^2) * V ≤ L*x) :
    (1+y^2)*(V+V) ≤ (1-y^2)*L := by
  rw [e]
  field_simp
  linarith only [k]

private theorem tail_preserve {b : ℝ} (hb : 15/8 ≤ b) {k : ℕ} (hk : 32 ≤ k) :
    (1+mass 32 b^2)*(V k b + V 32 b) ≤ (1-mass 32 b^2)*4.9 := by
  have h : 0 < b := by linarith
  have a := ratio_algebra (q_pos 0 b) (single_bias h) (scaled_full k (by norm_num : (1:ℝ) < 15/8) hb at_cutoff)
  have e := pow_le_pow_left₀ (mass_pos (by decide : 0 < 32) h).le
    (mass_anti (by decide : 0 < 1) h (by decide : 1 ≤ 32)) 2
  exact (mul_le_mul (add_le_add_right e 1) (add_le_add_right (V_mono h hk) _)
    (add_nonneg (V_pos (by omega) h).le (V_pos (by decide) h).le) (by positivity)).trans
    (a.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left e _) (by norm_num)))

theorem cold_extend {b : ℝ} (hb : 15/8 ≤ b) {k : ℕ} (hk : 32 ≤ k)
    (h : score 32 b < 0) : score k b < 0 := by
  have p : 0 < b := by linarith
  have e := pow_le_pow_left₀ (mass_pos (by omega : 0 < k) p).le
    (mass_anti (by decide : 0 < 32) p hk) 2
  have w := W_growth p hk
  have a := sub_nonneg.mpr (pow_le_one₀ (mass_pos (by decide : 0 < 32) p).le
    (mass_lt (by decide) p).le (n := 2))
  refine lt_of_le_of_lt (show score k b ≤ indicator (mass 32 b) (V k b) (W k b) from ?_) ?_
  · exact sub_le_sub (mul_le_mul_of_nonneg_right (add_le_add_right e _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (sub_le_sub_left e _) (W_pos (by omega) p).le)
  unfold score indicator at h
  unfold indicator
  linarith only [h, mul_le_mul_of_nonneg_left w a,
    mul_le_mul_of_nonneg_right (tail_preserve hb hk) (sub_nonneg.mpr (V_mono p hk))]

end PrimonParity.Prefix
