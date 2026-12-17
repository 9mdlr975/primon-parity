import PrimonParity.Calculus

/-!
# Alternating Dirichlet series: finite-difference bounds

For a step `d`, let Δ act by `f(x) - f(x+d)`. The derivative in the
energy label x intertwines with Δ. This gives uniform bounds on three
parameter derivatives of the Euler transform without a gamma integral.
-/

noncomputable section
open Real Filter Set Topology
namespace PrimonParity.Euler

def atom (j : ℕ) (x s : ℝ) := (-log x)^j * exp (-s * log x)

def fd (d : ℝ) (j : ℕ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, s => atom j x s
  | k+1, x, s => fd d j k x s - fd d j k (x+d) s

variable {s x d : ℝ} {k j : ℕ}

theorem atom_parameter (j : ℕ) (x s : ℝ) : HasDerivAt (atom j x) (atom (j+1) x s) s := by
  have h := (((hasDerivAt_id' s).fun_neg.mul_const (log x)).exp).const_mul ((-log x)^j)
  unfold atom
  convert h using 1
  rw [pow_succ]
  ring

theorem parameter (d : ℝ) (j k : ℕ) (x s : ℝ) :
    HasDerivAt (fd d j k x) (fd d (j+1) k x s) s := by
  induction k generalizing x with
  | zero => exact atom_parameter j x s
  | succ k ih => exact (ih x).fun_sub (ih (x+d))

private theorem atom_base (j : ℕ) (hx : 0 < x) (s : ℝ) :
    HasDerivAt (fun y => atom j y s)
      (-(s * atom j x (s+1) + j * atom (j-1) x (s+1))) x := by
  have D := Real.hasDerivAt_log hx.ne'
  have E := (D.fun_neg.pow j).fun_mul ((D.const_mul (-s)).exp)
  simp only [Pi.pow_apply] at E
  unfold atom
  convert E using 1
  rw [show -(s+1) * log x = -s * log x + -log x by ring, exp_add, exp_neg, exp_log hx]
  ring

theorem base (hd : 0 ≤ d) (j k : ℕ) (hx : 0 < x) (s : ℝ) :
    HasDerivAt (fun y => fd d j k y s)
      (-(s * fd d j k x (s+1) + j * fd d (j-1) k x (s+1))) x := by
  induction k generalizing x with
  | zero => exact atom_base j hx s
  | succ k ih =>
    have h := ih (x := x+d) (by linarith)
    have e := (ih hx).fun_sub (h.comp x ((hasDerivAt_id' x).add_const d))
    convert e using 1
    all_goals simp only [fd, Function.comp_def, mul_one]
    all_goals ring

private theorem base_zero (hd : 0 ≤ d) (k : ℕ) (hx : 0 < x) (s : ℝ) :
    HasDerivAt (fun y => fd d 0 k y s) (-(s * fd d 0 k x (s+1))) x := by
  simpa using base hd 0 k hx s

theorem zero_nonneg (hd : 0 ≤ d) (k : ℕ) (hx : 0 < x) (hs : 0 ≤ s) :
    0 ≤ fd d 0 k x s := by
  induction k generalizing x s with
  | zero => simp [fd, atom, (exp_pos _).le]
  | succ k ih =>
    have anti : AntitoneOn (fun t => fd d 0 k t s) (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi _)
        (fun _ hy => (base_zero hd k hy s).continuousAt.continuousWithinAt)
        (fun _ hy => (base_zero hd k (interior_subset hy) s).differentiableAt.differentiableWithinAt) ?_
      intro y hy
      have ht : 0 < y := interior_subset hy
      rw [(base_zero hd k ht s).deriv]
      exact neg_nonpos.mpr (mul_nonneg hs (ih ht (by linarith)))
    rw [fd]
    exact sub_nonneg.mpr (anti hx (by simp; linarith) (by linarith))

theorem zero_le_atom (hd : 0 ≤ d) (k : ℕ) (hx : 0 < x) (hs : 0 ≤ s) :
    fd d 0 k x s ≤ atom 0 x s := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [fd]
    exact (sub_le_self _ (zero_nonneg hd k (by linarith) hs)).trans ih

private theorem derivative_comparison {f F g G : ℝ → ℝ} {y C : ℝ} (h : x ≤ y)
    (hf : ∀ t ∈ Icc x y, HasDerivAt f (F t) t)
    (hg : ∀ t ∈ Icc x y, HasDerivAt g (G t) t)
    (he : ∀ t ∈ Icc x y, |F t| ≤ C * (-G t)) :
    |f x - f y| ≤ C * (g x - g y) := by
  have step (a : ℝ) (ha : |a| = 1) : C * g y + a * f y ≤ C * g x + a * f x := by
    have D (t) (ht : t ∈ Icc x y) := ((hg t ht).const_mul C).fun_add ((hf t ht).const_mul a)
    refine antitoneOn_of_deriv_nonpos (f := fun t => C * g t + a * f t) (convex_Icc x y)
      (fun t ht => (D t ht).continuousAt.continuousWithinAt)
      (fun t ht => (D t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      ?_ (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    intro t ht
    rw [(D t (interior_subset ht)).deriv]
    have h₀ := le_abs_self (a * F t)
    rw [abs_mul, ha, one_mul] at h₀
    linarith [he t (interior_subset ht)]
  rw [abs_le]
  constructor <;> linarith [step 1 (by norm_num), step (-1) (by norm_num)]

private theorem power_step {r : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hj : j ≤ 3) :
    s * r ^ j + (j:ℝ) * r ^ (j-1) ≤ (r+3) ^ j * s := by
  cases j with
  | zero => simp
  | succ j =>
    have a : (↑(j+1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hj
    have b : s * r + ↑(j+1 : ℕ) ≤ (r+3)*s := by linarith
    rw [Nat.succ_sub_one, pow_succ', pow_succ' (r+3)]
    calc
      _ = (s * r + ↑(j+1 : ℕ)) * r ^ j := by ring
      _ ≤ ((r+3)*s) * (r+3) ^ j := by gcongr; linarith
      _ = _ := by ring

private theorem base_bound {r : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hj : j ≤ 3)
    (hn : 0 ≤ fd d 0 k x (s+1))
    (he : ∀ l ≤ 3, |fd d l k x (s+1)| ≤ r ^ l * fd d 0 k x (s+1)) :
    |-(s * fd d j k x (s+1) + j * fd d (j-1) k x (s+1))| ≤
      (r+3)^j * -(-(s * fd d 0 k x (s+1))) := by
  rw [abs_neg, neg_neg]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hs), abs_mul, Nat.abs_cast]
  refine (add_le_add (mul_le_mul_of_nonneg_left (he j hj) (by linarith))
    (mul_le_mul_of_nonneg_left (he (j-1) (by omega)) (by positivity))).trans ?_
  convert mul_le_mul_of_nonneg_right (power_step hr hs hj) hn using 1 <;> ring

/-- Relative bound uniform even when the forward difference is very small. -/
theorem relative_bound (hd : 0 ≤ d) (k : ℕ) (hx : 1 ≤ x) (hs : 1 ≤ s) (hj : j ≤ 3) :
    |fd d j k x s| ≤ (x + (d+3)*k)^j * fd d 0 k x s := by
  have hx' : 0 < x := by linarith
  induction k generalizing x s j with
  | zero =>
    simp only [fd, atom, Nat.cast_zero, mul_zero, add_zero, pow_zero, one_mul, abs_mul,
      abs_pow, abs_neg, abs_of_nonneg (log_nonneg hx), abs_of_pos (exp_pos _)]
    gcongr
    · exact log_nonneg hx
    · linarith [log_le_sub_one_of_pos hx']
  | succ k ih =>
    rw [fd, fd, show x + (d+3)*↑(k+1 : ℕ) = x+d+(d+3)*k+3 by push_cast; ring]
    apply derivative_comparison (show x ≤ x+d by linarith)
      (fun y hy => base hd j k (hx'.trans_le hy.1) s)
      (fun y hy => base_zero hd k (hx'.trans_le hy.1) s)
    intro y hy
    have h₁ : 1 ≤ x+d+(d+3)*k := by
      have : 0 ≤ (d+3)*k := by positivity
      linarith
    have h₂ := zero_nonneg hd k (hx'.trans_le hy.1) (by linarith : 0 ≤ s+1)
    refine base_bound h₁ hs hj h₂ ?_
    intro l hl
    exact (ih (hx.trans hy.1) (by linarith) hl (hx'.trans_le hy.1)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := hx'.trans_le hy.1; positivity)
        (by linarith [hy.2]) _) h₂)

theorem uniform_bound (hd : 0 ≤ d) (hd' : d ≤ 2) (k : ℕ) (hs : 1 ≤ s) (hj : j ≤ 3) :
    |fd d j k 1 s| ≤ (1 + 5*(k:ℝ))^3 := by
  have h := relative_bound hd k le_rfl hs hj
  have e : fd d 0 k 1 s ≤ 1 := by
    simpa [atom] using zero_le_atom hd k zero_lt_one (zero_le_one.trans hs)
  refine (h.trans (mul_le_of_le_one_right (by positivity) e)).trans ?_
  refine (pow_le_pow_right₀ (by simp; positivity) hj).trans ?_
  gcongr
  linarith

end PrimonParity.Euler
