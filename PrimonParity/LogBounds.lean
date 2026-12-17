import PrimonParity.Calculus
import Mathlib.Data.Nat.Log

/-!
# Integer bounds for natural logarithms

After range reduction by powers of two, the argument of the odd power
series is at most one third. Every division of naturals rounds down.
-/

namespace PrimonParity.Fixed

open Real Finset

/-- Common denominator for fixed-point certificates. -/
def den : ℕ := 10^60

theorem den_pos : 0 < den := by decide

theorem den_real : (0:ℝ) < den := by exact_mod_cast den_pos

theorem div_bounds (n : ℕ) {m : ℕ} (h : 0 < m) :
    (↑(n / m) : ℝ) ≤ (n : ℝ) / m ∧ (n : ℝ) / m ≤ ↑(n / m) + 1 := by
  have H : (0:ℝ) < m := by exact_mod_cast h
  rw [le_div_iff₀ H, div_le_iff₀ H]
  constructor
  · exact_mod_cast Nat.div_mul_le_self n m
  · exact_mod_cast (Nat.lt_div_mul_add (a := n) h).le.trans_eq
      (show n / m * m + m = (n / m + 1) * m by ring)

/-- Lower approximation to half the log ratio at a/b. -/
def part (a b i : ℕ) : ℕ :=
  (den * a^(2*i+1)) / ((2*i+1) * b^(2*i+1))

def partialLog (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => partialLog a b n + part a b n

private theorem partialLog_eq (a b n : ℕ) :
    partialLog a b n = ∑ i ∈ range n, part a b i := by
  induction n <;> simp [partialLog, sum_range_succ, *]

private theorem part_valid (a i : ℕ) {b : ℕ} (hb : 0 < b) :
    (part a b i : ℝ) ≤ (den:ℝ) * (((a:ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ∧
    (den:ℝ) * (((a:ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ≤ part a b i + 1 := by
  have h := div_bounds (den*a^(2*i+1))
    (by positivity : 0 < (2*i+1) * b^(2*i+1))
  rw [show (den:ℝ) * (((a:ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) =
    (↑(den*a^(2*i+1) : ℕ) : ℝ) / ↑((2*i+1)*b^(2*i+1) : ℕ) by
      push_cast
      rw [div_pow]
      simp only [div_eq_mul_inv, mul_inv]
      ring]
  exact h

private theorem partialLog_valid (a : ℕ) {b : ℕ} (hb : 0 < b) (n : ℕ) :
    (partialLog a b n : ℝ) ≤ den * ∑ i ∈ range n, ((a:ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1) ∧
    (den:ℝ) * (∑ i ∈ range n, ((a:ℝ)/b)^(2*i+1)/(2*(i:ℝ)+1)) ≤ partialLog a b n + (n:ℝ) := by
  rw [partialLog_eq, Nat.cast_sum, Finset.mul_sum]
  refine ⟨sum_le_sum fun i _ => (part_valid a i hb).1, ?_⟩
  have d := sum_le_sum (s := range n) fun i _ => (part_valid a i hb).2
  simpa [Finset.sum_add_distrib] using d

def ratioLog (a b : ℕ) := 2 * partialLog a b 64

private theorem rem_bound {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1/3) :
    2 * (den:ℝ) * (x^(2*64+1)/(1-x^2)) ≤ 1 := by
  have e : 0 < 1-x^2 := by nlinarith
  calc
    _ ≤ 2 * (den:ℝ) * ((1/3:ℝ)^(2*64+1)/(1-(1/3:ℝ)^2)) := by
      have := den_real
      gcongr
    _ ≤ 1 := by norm_num [den]

theorem ratioLog_valid {a b : ℕ} (hb : 0 < b) (ha : 3*a ≤ b) :
    let u : ℝ := a / (b:ℝ)
    (ratioLog a b : ℝ) ≤ den * log ((1+u)/(1-u)) ∧
    den * log ((1+u)/(1-u)) ≤ ratioLog a b + 129 := by
  have hp : (0:ℝ)< b := by exact_mod_cast hb
  have hu : (0:ℝ) ≤ (a:ℝ)/b := by positivity
  have hu' : (a:ℝ)/b ≤ 1/3 := by
    rw [div_le_div_iff₀ hp (by norm_num)]
    rw [mul_comm, one_mul]
    exact_mod_cast ha
  have h₁ : (a:ℝ)/b < 1 := by linarith
  have l := mul_le_mul_of_nonneg_left (sum_range_le_log_div hu h₁ 64) den_real.le
  have r := mul_le_mul_of_nonneg_left (log_div_le_sum_range_add hu h₁ 64) den_real.le
  have t := partialLog_valid a hb 64
  push_cast at t
  dsimp only [ratioLog]
  push_cast
  constructor
  · linarith only [l, t.1]
  · linarith only [r, t.2, rem_bound hu hu']

/-- A lower bound for the scaled log of n. -/
def logLo (n : ℕ) :=
  let k := n.log2
  let p := 2^k
  k * ratioLog 1 3 + ratioLog (n-p) (n+p)

def logHi (n : ℕ) := logLo n + (n.log2+1)*129

theorem log_bounds {n : ℕ} (hn : 0 < n) :
    (logLo n : ℝ) ≤ den * log n ∧ (den:ℝ) * log n ≤ logHi n := by
  let k := n.log2
  let p := 2^k
  have hp : 0 < p := by unfold p; positivity
  have hpn : p ≤ n := Nat.log2_self_le hn.ne'
  have hnp : n < 2*p := by
    rw [show 2*p = 2^(k+1) from (pow_succ' 2 k).symm]
    exact (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)
  have h₀ := ratioLog_valid (by decide : 0<3) (by decide : 3*1 ≤ 3)
  dsimp only at h₀
  rw [show (1+(↑(1:ℕ):ℝ)/↑(3:ℕ))/(1-(↑(1:ℕ):ℝ)/↑(3:ℕ)) = 2 by norm_num] at h₀
  have h := ratioLog_valid (by omega : 0 < n+p) (by omega : 3*(n-p) ≤ n+p)
  dsimp only at h
  have a : (0:ℝ)<n := by exact_mod_cast hn
  have b : (0:ℝ)<p := by exact_mod_cast hp
  rw [show (1+(↑(n-p):ℝ)/↑(n+p))/(1-(↑(n-p):ℝ)/↑(n+p)) = (n:ℝ)/p by
    rw [Nat.cast_sub hpn, Nat.cast_add]
    have : 0 < 1 - ((n:ℝ)-p)/(n+p) := by
      rw [sub_pos, div_lt_one (by positivity)]
      linarith
    rw [div_eq_div_iff this.ne' b.ne']
    field_simp
    ring, log_div a.ne' b.ne', show log (p:ℝ) = k * log 2 by
      simp [p, log_pow]] at h
  have H := mul_le_mul_of_nonneg_left h₀.1 (Nat.cast_nonneg (α := ℝ) k)
  have G := mul_le_mul_of_nonneg_left h₀.2 (Nat.cast_nonneg (α := ℝ) k)
  change (↑(k * ratioLog 1 3 + ratioLog (n-p) (n+p) : ℕ) : ℝ) ≤ _ ∧
    _ ≤ (↑(k * ratioLog 1 3 + ratioLog (n-p) (n+p) + (k+1)*129 : ℕ) : ℝ)
  push_cast
  constructor <;> linarith only [H, G, h.1, h.2]

end PrimonParity.Fixed
