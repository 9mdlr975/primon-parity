import PrimonParity.PrimeCache
import PrimonParity.LogIntervals

/-!
# Finite-prime numerical inputs

To evaluate at t/256, a proposed lower bound for p^(-t/256) is checked
by raising positive integers to powers. Adjacent integers give the two
ends of the interval. There is no transcendental oracle.
-/

namespace PrimonParity.Prefix.Cache
open Fixed Real

noncomputable def arg (t : ℕ) : ℝ := t / (256:ℝ)

def unit : ℕ := 10^18

def fetch : List ℕ → ℕ → ℕ
  | [], _ => 0
  | n :: _, 0 => n
  | _ :: t, i+1 => fetch t i

def boltz (y : ℕ) : Box := ⟨(10^42*y : ℕ), (10^42*(y+1) : ℕ)⟩

def one := Box.integer 1

def accepts (i t y : ℕ) : Bool :=
  let b := boltz y
  decide (y^256 * (p i)^t ≤ unit^256) && decide (unit^256 ≤ (y+1)^256 * (p i)^t) &&
  (one - b*b).pos && (one + b).pos

def verifyRow (t : ℕ) (ys : List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => verifyRow t ys n && accepts n t (fetch ys n)

def ValidRow (t : ℕ) (ys : List ℕ) (n : ℕ) : Prop :=
  n ≤ 192 ∧ 0 < t ∧ ∀ i < n, accepts i t (fetch ys i) = true

theorem verify_valid {t n : ℕ} {ys : List ℕ} (h : verifyRow t ys n = true)
    (hn : n ≤ 192) (ht : 0 < t) : ValidRow t ys n := by
  refine ⟨hn,ht,?_⟩
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [verifyRow,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a|rfl
    · exact ih h.1 i a
    · exact h.2

private theorem q_identity (i t : ℕ) :
    ((unit:ℝ) * q i (arg t))^256 * (prime i:ℝ)^t = (unit:ℝ)^256 := by
  have h : (0:ℝ) < prime i := by linarith [p_ge i]
  rw [mul_pow,q, ← exp_nat_mul,
    show (↑(256:ℕ):ℝ) * (-arg t * E i) = -((t:ℝ) * log (prime i)) by
      rw [arg,E]; push_cast; ring,
    exp_neg, exp_nat_mul, exp_log h]
  field_simp

theorem boltz_valid {i t y : ℕ} (hi : i < 192) (g : accepts i t y = true) :
    Holds (boltz y) (q i (arg t)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,p_eq hi] at g
  have u := q_pos i (arg t)
  have h : (0:ℝ) < prime i := by linarith [p_ge i]
  have l : (y:ℝ) ≤ unit * q i (arg t) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (256:ℕ) ≠ 0 by decide)).mp
    apply le_of_mul_le_mul_right _ (pow_pos h t)
    rw [q_identity]
    exact_mod_cast g.1.1.1
  have r : (unit:ℝ) * q i (arg t) ≤ (y:ℝ) + 1 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (256:ℕ) ≠ 0 by decide)).mp
    apply le_of_mul_le_mul_right _ (pow_pos h t)
    rw [q_identity]
    exact_mod_cast g.1.1.2
  have e : (den:ℝ) = 10^42 * (unit:ℝ) := by norm_num [den,unit]
  simp only [Holds,boltz,e]
  push_cast
  rw [mul_assoc]
  have d : (0:ℝ) ≤ 10^42 := by positivity
  simpa only [show (10:ℝ)^42 = 1000000000000000000000000000000000000000000 by norm_num] using
    And.intro (mul_le_mul_of_nonneg_left l d) (mul_le_mul_of_nonneg_left r d)

structure Sample where
  speed : Box
  decay : Box
  second : Box
  third : Box
  bias : Box

def sample (i y : ℕ) : Sample :=
  let e := energy i
  let b := boltz y
  let t := one - b*b
  let a := (e*(one+b*b)).quot t
  let v := (e.scale 2*b).quot t
  ⟨v,a,v*a,v*(a*a+v*v),(one-b).quot (one+b)⟩

structure Sample.Valid (x : Sample) (i : ℕ) (b : ℝ) : Prop where
  first : Holds x.speed (v i b)
  decay : Holds x.decay (rate i b)
  second : Holds x.second (w i b)
  third : Holds x.third (r i b)
  bias : Holds x.bias (PrimonParity.bias (q i b))

theorem arg_pos {t : ℕ} (h : 0 < t) : 0 < arg t := by unfold arg; positivity

theorem sample_valid {n i t : ℕ} {ys : List ℕ} (g : ValidRow t ys n) (hi : i < n) :
    (sample i (fetch ys i)).Valid i (arg t) := by
  have a := g.2.2 i hi
  have u := arg_pos g.2.1
  have e := energy_valid (hi.trans_le g.1)
  have b := boltz_valid (hi.trans_le g.1) a
  simp only [accepts, Bool.and_eq_true] at a
  have d := Holds.one.sub b.square
  have l := (e.scale₂.mul b).quot d a.1.2
  have h := (e.mul (Holds.one.add b.square)).quot d a.1.2
  rw [← rate_eq i u] at h
  change Holds _ (speed (E i) (q i (arg t))) at l
  rw [← v_eq i u] at l
  exact ⟨l,h,l.mul h,l.mul (h.square.add l.square),
    (Holds.one.sub b).quot (Holds.one.add b) a.2⟩

structure Data where
  v : Box
  w : Box
  r : Box
  m : Box

def eval (ys : List ℕ) : ℕ → Data
  | 0 => ⟨Box.integer 0,Box.integer 0,Box.integer 0,one⟩
  | n+1 =>
    let a := eval ys n
    let b := sample n (fetch ys n)
    ⟨a.v+b.speed,a.w+b.second,a.r+b.third,a.m*b.bias⟩

structure Data.Valid (a : Data) (k : ℕ) (b : ℝ) : Prop where
  v : Holds a.v (V k b)
  w : Holds a.w (W k b)
  r : Holds a.r (R k b)
  m : Holds a.m (mass k b)

theorem eval_valid {n k t : ℕ} {ys : List ℕ} (g : ValidRow t ys n) (hk : k ≤ n) :
    (eval ys k).Valid k (arg t) := by
  induction k with
  | zero =>
    constructor <;>
      simp only [V,W,R,mass_product _ (arg_pos g.2.1),Finset.range_zero,
        Finset.sum_empty,Finset.prod_empty]
    · exact Holds.zero
    · exact Holds.zero
    · exact Holds.zero
    · exact Holds.one
  | succ k ih =>
    have a := ih (by omega)
    have e := sample_valid g (show k < n from hk)
    have m := a.m.mul e.bias
    rw [mass_product _ (arg_pos g.2.1), ← Finset.prod_range_succ, ← mass_product _ (arg_pos g.2.1)] at m
    refine ⟨?_,?_,?_,m⟩
    · rw [V,Finset.sum_range_succ]
      exact a.v.add e.first
    · rw [W,Finset.sum_range_succ]
      exact a.w.add e.second
    · rw [R,Finset.sum_range_succ]
      exact a.r.add e.third

end PrimonParity.Prefix.Cache
