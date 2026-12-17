import PrimonParity.TwoPrimes
import PrimonParity.Variance

/-!
# Ordered prime modes

Here k is a cardinality and i is a zero-based index. Each mode has
speed v and logarithmic decay rate a. The two useful identities are
v' = −av and a' = −v².
-/

noncomputable section
open Real Set
namespace PrimonParity.Prefix

def prime (i : ℕ) := Nat.nth Nat.Prime i
def E (i : ℕ) := log (prime i)
def q (i : ℕ) (b : ℝ) := exp (-b * E i)
def v (i : ℕ) (b : ℝ) := E i / sinh (b * E i)
def rate (i : ℕ) (b : ℝ) := E i * coth (b * E i)
def w (i : ℕ) (b : ℝ) := v i b * rate i b
def r (i : ℕ) (b : ℝ) := v i b * (rate i b ^ 2 + v i b ^ 2)

theorem prime_spec (i) : (prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem ordered : StrictMono prime := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem p_ge (i) : (2:ℝ) ≤ prime i := by exact_mod_cast (prime_spec i).two_le

theorem E_pos (i) : 0 < E i := log_pos (by linarith [p_ge i])

theorem E_mono : StrictMono E := by
  intro i j hij
  exact log_lt_log (by linarith [p_ge i]) (by exact_mod_cast ordered hij)

variable {b : ℝ}

theorem q_eq (i) (b) : q i b = (prime i : ℝ)^(-b) := by
  rw [q, E, Real.rpow_def_of_pos (by linarith [p_ge i]), mul_comm]

theorem q_pos (i b) : 0 < q i b := exp_pos _

theorem q_lt (i) (hb : 0 < b) : q i b < 1 :=
  exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) (E_pos i))

theorem sh_pos (i) (hb : 0 < b) : 0 < sinh (b * E i) := sinh_pos_iff.mpr (mul_pos hb (E_pos i))

theorem v_pos (i) (hb : 0 < b) : 0 < v i b := div_pos (E_pos i) (sh_pos i hb)

theorem rate_pos (i) (hb : 0 < b) : 0 < rate i b :=
  mul_pos (E_pos i) (div_pos (cosh_pos _) (sh_pos i hb))

theorem w_pos (i) (hb : 0 < b) : 0 < w i b := mul_pos (v_pos _ hb) (rate_pos _ hb)

theorem v_eq (i) (hb : 0 < b) : v i b = speed (E i) (q i b) := by
  have t := q_pos i b
  have u := sub_pos.mpr (pow_lt_one₀ t.le (q_lt i hb) (show (2:ℕ) ≠ 0 by decide))
  have a : exp (b * E i) = (q i b)⁻¹ := by rw [q,neg_mul,exp_neg,inv_inv]
  rw [v, sinh_eq, a, ← neg_mul, ← q, speed]
  generalize q i b = y at t u ⊢
  have l : 0 < y⁻¹-y := by
    rw [sub_pos, inv_eq_one_div, lt_div_iff₀ t, ← sq]
    exact sub_pos.mp u
  field_simp

theorem rate_eq (i) (hb : 0 < b) : rate i b = E i * (1 + q i b ^ 2) / (1 - q i b ^ 2) := by
  have t := q_pos i b
  have u := sub_pos.mpr (pow_lt_one₀ t.le (q_lt i hb) (show (2:ℕ) ≠ 0 by decide))
  have a : exp (b * E i) = (q i b)⁻¹ := by rw [q,neg_mul,exp_neg,inv_inv]
  rw [rate, coth, sinh_eq, cosh_eq, a, ← neg_mul, ← q]
  generalize q i b = y at t u ⊢
  have l : 0 < y⁻¹-y := by
    rw [sub_pos, inv_eq_one_div, lt_div_iff₀ t, ← sq]
    exact sub_pos.mp u
  field_simp

theorem w_eq (i) (hb : 0 < b) : w i b = accel (E i) (q i b) := by
  rw [w,v_eq i hb,rate_eq i hb,speed,accel, ← mul_div_mul_comm, ← sq]
  ring

theorem rate_ge (i) (hb : 0 < b) : E i ≤ rate i b := by
  rw [rate_eq i hb, le_div_iff₀ (sub_pos.mpr (pow_lt_one₀ (q_pos _ _).le (q_lt i hb) (by decide)))]
  exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (q i b)]) (E_pos i).le

theorem v_deriv (i) (hb : 0 < b) : HasDerivAt (v i) (-w i b) b := by
  have g := (hasDerivAt_const b (E i)).div ((hasDerivAt_id' b).mul_const (E i)).sinh
    (sh_pos i hb).ne'
  convert! g using 1
  unfold w v rate coth
  ring

theorem rate_deriv (i) (hb : 0 < b) : HasDerivAt (rate i) (-(v i b ^ 2)) b := by
  have d := (hasDerivAt_id' b).mul_const (E i)
  have g := (d.cosh.div d.sinh (sh_pos i hb).ne').const_mul (E i)
  convert! g using 1
  have t := cosh_sq (b*E i)
  unfold v
  rw [div_pow]
  simp only [one_mul]
  have h := sh_pos i hb
  generalize sinh (b * E i) = s at h t ⊢
  generalize cosh (b * E i) = c at t ⊢
  field_simp
  linear_combination (E i)^2 * t

theorem w_deriv (i) (hb : 0 < b) : HasDerivAt (w i) (-r i b) b := by
  convert! (v_deriv i hb).fun_mul (rate_deriv i hb) using 1
  unfold r w
  ring

private theorem sh_le (x : ℝ) (hx : 0 < x) : sinh x ≤ x * cosh x := by
  have d (y : ℝ) : HasDerivAt (fun z => z*cosh z - sinh z) (y*sinh y) y := by
    simpa using ((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).fun_sub (hasDerivAt_sinh y)
  have m : MonotoneOn (fun z => z*cosh z - sinh z) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).differentiableAt.differentiableWithinAt) (fun y hy => by
        rw [(d y).deriv]
        exact mul_nonneg (interior_subset hy) (sinh_nonneg_iff.mpr (interior_subset hy)))
  simpa using m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx.le

theorem scaled_speed_anti : AntitoneOn (fun y => y / sinh y) (Ioi 0) := by
  have d (y : ℝ) (h : 0 < y) := (hasDerivAt_id' y).div (hasDerivAt_sinh y)
    (sinh_pos_iff.mpr h).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun y h => (d y h).continuousAt.continuousWithinAt)
    (fun y h => (d y (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  have h : 0 < y := interior_subset hy
  have e := (d y h).deriv
  simp only [Pi.div_def,one_mul] at e
  rw [e]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sh_le y h)) (sq_nonneg _)

theorem scaled_rate_mono : MonotoneOn (fun y => y * coth y) (Ioi 0) := by
  have d (y : ℝ) (h : 0 < y) :=
    ((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).div (hasDerivAt_sinh y) (sinh_pos_iff.mpr h).ne'
  simp only [coth, ← mul_div_assoc]
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun y h => (d y h).continuousAt.continuousWithinAt)
    (fun y h => (d y (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
  intro y hy
  have h : 0 < y := interior_subset hy
  have e := (d y h).deriv
  simp only [Pi.div_def,one_mul] at e
  rw [e]
  apply div_nonneg _ (sq_nonneg _)
  have H := (self_le_sinh_iff.mpr h.le).trans
    (le_mul_of_one_le_left (sinh_pos_iff.mpr h).le (one_le_cosh y))
  linear_combination H + y * cosh_sq_sub_sinh_sq y

theorem rate_mono (hb : 0 < b) : Monotone (fun i => rate i b) := by
  intro i j h
  apply le_of_mul_le_mul_left _ hb
  unfold rate
  rw [← mul_assoc, ← mul_assoc]
  exact scaled_rate_mono (mul_pos hb (E_pos i)) (mul_pos hb (E_pos j))
    (mul_le_mul_of_nonneg_left (E_mono.monotone h) hb.le)

theorem rate_anti (i) : AntitoneOn (rate i) (Ioi 0) :=
  antitoneOn_of_deriv_nonpos (convex_Ioi _)
    (fun _ h => (rate_deriv i h).continuousAt.continuousWithinAt)
    (fun _ h => (rate_deriv i (interior_subset h)).differentiableAt.differentiableWithinAt)
    (fun _ h => by rw [(rate_deriv i (interior_subset h)).deriv]; exact neg_nonpos.mpr (sq_nonneg _))

theorem v_le_one (i) (hb : 1 ≤ b) : v i b ≤ 1 := by
  exact (div_le_one (sh_pos i (by linarith : 0 < b))).mpr
    ((le_mul_of_one_le_left (E_pos i).le hb).trans (self_le_sinh_iff.mpr
      (mul_nonneg (by linarith) (E_pos i).le)))

end PrimonParity.Prefix
