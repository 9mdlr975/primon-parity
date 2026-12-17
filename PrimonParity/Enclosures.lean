import PrimonParity.Moments

/-!
# Horner evaluation with rigorous remainder

A table can be supplied for efficiency. Its entries must first compare equal
to the independently defined integer enclosures, in the kernel.
-/

namespace PrimonParity.Fixed
open Finset

abbrev Table := ℕ → Box

def lookup : List Box → ℕ → Box
  | [], _ => Box.integer 0
  | b :: _, 0 => b
  | _ :: t, i+1 => lookup t i

def checkTable (T : Table) (F : Family) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => decide (T n = moment F a n) && checkTable T F a n

def Accurate (T : Table) (F : Family) (a : ℕ) : Prop :=
  ∀ i < 63, Holds (T i) (F.poly i a)

theorem checked {T : Table} {F : Family} {a : ℕ} (h : checkTable T F a 63 = true) :
    Accurate T F a := by
  suffices ∀ n, checkTable T F a n = true → ∀ i < n, Holds (T i) (F.poly i a) from this 63 h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [checkTable, Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨e,hs⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
    · exact ih hs i l
    · rw [e]
      exact moment_valid _ _ _

def horner (T : Table) (h : Box) (j : ℕ) : ℕ → ℕ → Box
  | 0, _ => Box.integer 0
  | n+1, i => (T (j+i)).add ((h.mul (horner T h j n (i+1))).divNat (i+1))

noncomputable def hornerReal (T : ℕ → ℝ) (h : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n+1, i => T i + h * hornerReal T h n (i+1) / ((i:ℝ)+1)

theorem horner_eq (T : ℕ → ℝ) (h : ℝ) (n i : ℕ) :
    h^i / (i.factorial : ℝ) * hornerReal T h n i =
      ∑ k ∈ range n, T (i+k) * h^(i+k) / (i+k).factorial := by
  induction n generalizing i with
  | zero => simp [hornerReal]
  | succ n ih =>
    rw [hornerReal, sum_range_succ']
    have t : (∑ k ∈ range n, T (i+(k+1)) * h^(i+(k+1)) / (i+(k+1)).factorial) =
        h^(i+1) / ((i+1).factorial : ℝ) * hornerReal T h n (i+1) := by
      rw [ih (i+1)]
      exact sum_congr rfl fun k _ => by rw [show i+(k+1)=i+1+k by omega]
    rw [t, Nat.add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    simp only [div_eq_mul_inv, mul_inv]
    ring_nf

theorem horner_valid {T : Table} {F : Family} {a : ℕ} {s : ℝ} {b : Box}
    (ht : Accurate T F a) (hb : Holds b (s-a)) (j n : ℕ) (hn : j+n ≤ 63) :
    Holds (horner T b j n 0) (F.series j n a s) := by
  let f := fun k => F.poly (j+k) a
  have e (m i : ℕ) (h : j+i+m ≤ 63) :
      Holds (horner T b j m i) (hornerReal f (s-a) m i) := by
    induction m generalizing i with
    | zero => rw [horner, hornerReal]; exact Holds.zero
    | succ m ih =>
      rw [horner, hornerReal, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
      exact (ht (j+i) (by omega)).add
        ((hb.mul (ih (i+1) (by omega))).divNat (Nat.succ_pos i))
  have H := horner_eq f (s-a) n 0
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add] at H
  have E := e n 0 hn
  rw [H] at E
  exact E

def radius (j n : ℕ) :=
  den * (4 * (1 + 5*192)^3) / 2^193 + 1 +
  (den * (192 * 6^(j+n)) / (2^n * n.factorial) + 1)

theorem radius_valid (j n : ℕ) :
    (den:ℝ) * (4 * Euler.majorant 192 + Family.truncError j n) ≤ radius j n := by
  have p := (div_bounds (den * (4 * (1+5*192)^3)) (by positivity : 0 < 2^193)).2
  have q := (div_bounds (den * (192 * 6^(j+n))) (by positivity : 0 < 2^n * n.factorial)).2
  rw [radius, mul_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  refine add_le_add (le_trans ?_ p) (le_trans ?_ q)
  · unfold Euler.majorant
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← mul_div_assoc,
      ← mul_assoc, Nat.reduceAdd]
    exact le_rfl
  · unfold Family.truncError
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc]
    exact le_rfl

def enclose (T : Table) (b : Box) (j n : ℕ) :=
  (horner T b j n 0).widen (radius j n)

theorem enclose_valid {T : Table} {F : Family} {a : ℕ} {s : ℝ} {b : Box} {j n : ℕ}
    (ht : Accurate T F a) (hb : Holds b (s-a)) (hj : j ≤ 3) (hn : 0 < n) (hn' : n ≤ 60)
    (hs : 1 ≤ s) (hr : |s-a| ≤ 1/2) : Holds (enclose T b j n) (F.value j s) := by
  apply (horner_valid ht hb j n (by omega)).widen
  exact (mul_le_mul_of_nonneg_left (F.uniform_error hj hn (Nat.cast_nonneg a) hs hr)
    den_real.le).trans (radius_valid j n)

end PrimonParity.Fixed
