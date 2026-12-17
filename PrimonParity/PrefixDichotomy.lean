import PrimonParity.PrimeLower
import PrimonParity.Centered
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A dichotomy uniform in the length of the prime prefix

Either the support is narrow enough for the elementary variance bound,
or the speed exceeds 1.26/(β−1). Only the latter case needs an infinite
sum estimate. All hypotheses about the first fifteen primes are finite.
-/

noncomputable section
open Real Set
namespace PrimonParity.Prefix

structure Start : Prop where
  next : 40 ≤ prime 15
  length : S 15 ≤ 4.55
  speed : 5 ≤ V 15 1
  quarter : 3.4 ≤ V 15 1.25

private theorem endpoint_exp : (1.26:ℝ) + 1.95 * exp (-2*1.26) < 1.43 := by
  have h : 12 < exp 2.52 := by
    rw [show (2.52:ℝ) = 1+1+0.52 by norm_num, exp_add, exp_add]
    have d := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.52) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at d
    rw [show (0.52:ℝ) = 13/25 by norm_num]
    refine lt_of_lt_of_le ?_ (mul_le_mul (mul_self_le_mul_self
      (by norm_num) exp_one_gt_d9.le) d (by norm_num) (by positivity))
    norm_num
  rw [show (-2:ℝ)*1.26 = -2.52 by norm_num, exp_neg, inv_eq_one_div]
  have d : 1 / exp 2.52 < (1:ℝ)/12 := one_div_lt_one_div_of_lt (by norm_num) h
  linarith

private theorem tangent_exp {d : ℝ} (hd : 0 < d) :
    1.43 < 3.4*d + 1.95 * exp (-d*4.55) := by
  have e := add_one_le_exp (1 + -d*4.55)
  rw [exp_add] at e
  have h := e.trans (mul_le_mul_of_nonneg_right exp_one_lt_d9.le (exp_pos _).le)
  linarith only [h,hd]

private theorem convex_bound {l r x t : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (a : l + 1.95*exp (-2*l) < t) (b : r + 1.95*exp (-2*r) < t) :
    x + 1.95*exp (-2*x) < t := by
  have e : x ∈ segment ℝ l r := by rw [segment_eq_Icc (hl.trans hr)]; exact ⟨hl,hr⟩
  obtain ⟨u,v,hu,hv,hs,hx⟩ := e
  simp only [smul_eq_mul] at hx
  have c := convexOn_exp.2 (x := -2*l) (y := -2*r) (mem_univ _) (mem_univ _) hu hv hs
  simp only [smul_eq_mul] at c
  rw [show u * (-2*l) + v * (-2*r) = -2*x by rw [← hx]; ring] at c
  have H : u*(l+1.95*exp (-2*l)) + v*(r+1.95*exp (-2*r)) < t := by
    calc
      _ ≤ u * max (l + 1.95*exp (-2*l)) (r + 1.95*exp (-2*r)) +
          v * max (l + 1.95*exp (-2*l)) (r + 1.95*exp (-2*r)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hu)
          (mul_le_mul_of_nonneg_left (le_max_right ..) hv)
      _ < t := by rw [← add_mul, hs, one_mul]; exact max_lt a b
  linarith only [c,H,hx]

theorem Start.fast {k : ℕ} (g : Start) (hk : 15 ≤ k)
    {b : ℝ} (hb : 1 < b) (hu : b ≤ 1.25) (wide : 2 * V k b ≤ S k) :
    1.26 < (b-1)*V k b := by
  let d := b-1
  have hd : 0 < d := sub_pos.mpr hb
  have e : 1+d = b := by unfold d; ring
  have v := g.quarter.trans (V_anti 15 (zero_lt_one.trans hb) hu)
  have H := damped_floor hk g.next hd
  rw [e] at H
  have A : exp (-d*4.55) ≤ exp (-d*S 15) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left g.length (by linarith))
  have B : exp (-d*S k) ≤ exp (-2*(d*V k b)) := exp_le_exp.mpr (by nlinarith)
  change 1.26 < d*V k b
  by_contra! h
  have hi : 3.4*d ≤ d*V k b := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (v.trans (V_mono (by linarith : 0 < b) hk)) hd.le
  have l : 3.4*d + 1.95*exp (-2*(3.4*d)) < 3.4*d + 1.95*exp (-d*4.55) := by
    apply add_lt_add_right <| mul_lt_mul_of_pos_left _ (by norm_num)
    exact exp_lt_exp.mpr (by linarith)
  have c := convex_bound hi h l (endpoint_exp.trans (tangent_exp hd))
  linarith only [c,H,A,B,mul_le_mul_of_nonneg_left v hd.le]

theorem Start.large {k : ℕ} (g : Start) (hk : 15 ≤ k) :
    S k + 1/3 < V k 1 := by
  have h := prefix_floor hk g.next
  have e := V_mono zero_lt_one hk
  linarith only [h,e,g.length,g.speed]

theorem min_energy (i : ℕ) : 2/3 ≤ E i :=
  le_trans (by linarith [log_two_gt_d9] : (2:ℝ)/3 ≤ log 2)
    (log_le_log (by norm_num) (p_ge i))

theorem max_rate {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (h : 1 ≤ b) {i : ℕ} (hi : i < k) :
    rate i b ≤ S k + 1/3 := by
  have p : (5:ℝ) ≤ prime k := by
    have d := ordered.monotone hk
    have e : prime 2 = 5 := Nat.nth_prime_two_eq_five
    rw [e] at d
    exact_mod_cast d
  have a := (rate_mono (zero_lt_one.trans_le h) hi.le).trans
    ((rate_anti k (mem_Ioi.mpr zero_lt_one) (zero_lt_one.trans_le h) h).trans (rate_one_le k))
  exact a.trans (add_le_add (next_log_le _) (by rw [div_le_iff₀ (by positivity)]; linarith))

theorem narrow {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (h : 1 ≤ b) (v₀ : 3.4 ≤ V k b)
    (hs : S k ≤ 2 * V k b) : transverse k b := by
  have hb := zero_lt_one.trans_le h
  let t := V k b + 1/2
  have e (i) (hi : i < k) : (rate i b - t)^2 + v i b^2 ≤ (V k b - 1/6)^2 + 1 := by
    have g := (min_energy i).trans (rate_ge i hb)
    have d := max_rate hk h hi
    have l : |rate i b - t| ≤ V k b - 1/6 := by
      unfold t
      rw [abs_le]
      constructor <;> linarith
    have a := pow_le_pow_left₀ (abs_nonneg _) l 2
    rw [sq_abs] at a
    exact add_le_add a (pow_le_one₀ (v_pos i hb).le (v_le_one i h))
  apply via_center (by omega) hb t
  rw [X_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range k, v i b * ((V k b - 1/6)^2 + 1) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (e i (Finset.mem_range.mp hi)) (v_pos _ hb).le
    _ < V k b^3 := by
      rw [← Finset.sum_mul, ← V, pow_succ' (V k b) 2]
      apply mul_lt_mul_of_pos_left _ (by linarith)
      nlinarith

theorem hot_of_rate {k : ℕ} (hk : 0 < k) (h : ∀ i < k, rate i 1 < V k 1)
    {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) : 0 < score k b := by
  have speed : V k 1 ≤ b * V k b := by
    rw [V, V, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [v, v, one_mul, ← mul_div_assoc]
    exact scaled_speed_anti (mul_pos hb (E_pos i)) (E_pos i)
      (mul_le_of_le_one_left (E_pos i).le hu)
  have hi (i) (e : i < k) : rate i b < V k b := by
    have d := scaled_rate_mono (mul_pos hb (E_pos i)) (E_pos i)
      (mul_le_of_le_one_left (E_pos i).le hu)
    apply lt_of_mul_lt_mul_left _ hb.le
    apply lt_of_lt_of_le _ speed
    have f := h i e
    unfold rate at f ⊢
    rw [one_mul] at f
    rw [← mul_assoc]
    exact lt_of_le_of_lt d f
  have H : W k b < V k b ^ 2 := by
    rw [W,sq]
    conv_rhs => lhs; rw [V]
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk.ne')
      fun i h => mul_lt_mul_of_pos_left (hi i (Finset.mem_range.mp h)) (v_pos i hb)
  unfold score indicator
  linarith only [H, mul_nonneg (sq_nonneg (mass k b)) (sq_nonneg (V k b)),
    mul_nonneg (sq_nonneg (mass k b)) (W_pos hk hb).le]

end PrimonParity.Prefix
