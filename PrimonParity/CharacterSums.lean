import PrimonParity.RealCharacter

/-!
# Exact character sum bounds

We certify the maximum and minimum over a full period, as well as
cancellation exactly halfway through the period. Blocks of 64 keep the
recursion shallow.
-/

namespace PrimonParity.RealQuadratic
open Finset

def subtotal (a n : ℕ) := ∑ i ∈ range n, chi (a+i+1)

theorem subtotal_add (a n m : ℕ) : subtotal a (n+m) = subtotal a n + subtotal (a+n) m := by
  simp only [subtotal, Finset.sum_range_add, Nat.add_assoc]

structure Bounds where
  total : ℤ
  low : ℤ
  high : ℤ

namespace Bounds

def join (s t : Bounds) : Bounds :=
  ⟨s.total + t.total, min s.low (s.total + t.low), max s.high (s.total + t.high)⟩

def chunk (a : ℕ) : ℕ → Bounds
  | 0 => ⟨0,0,0⟩
  | n+1 =>
      let s := chunk a n
      let u := s.total + chi (a+n+1)
      ⟨u, min s.low u, max s.high u⟩

def blocks : ℕ → Bounds
  | 0 => ⟨0,0,0⟩
  | k+1 => (blocks k).join (chunk (64*k) 64)

def summary (n : ℕ) := (blocks (n/64)).join (chunk (64*(n/64)) (n%64))

structure Valid (s : Bounds) (a n : ℕ) : Prop where
  total : s.total = subtotal a n
  bounded : ∀ i ≤ n, s.low ≤ subtotal a i ∧ subtotal a i ≤ s.high

theorem valid_join {s t : Bounds} {a n m : ℕ} (h : s.Valid a n) (k : t.Valid (a+n) m) :
    (s.join t).Valid a (n+m) := by
  refine ⟨by rw [join, subtotal_add]; simp only [h.total,k.total], ?_⟩
  intro i hi
  simp only [join, h.total]
  by_cases l : i ≤ n
  · exact ⟨min_le_of_left_le (h.bounded i l).1, le_max_of_le_left (h.bounded i l).2⟩
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge l)
    rw [subtotal_add]
    have e := k.bounded j (by omega)
    exact ⟨min_le_of_right_le (add_le_add_right e.1 _), le_max_of_le_right (add_le_add_right e.2 _)⟩

theorem valid_chunk (a n : ℕ) : (chunk a n).Valid a n := by
  induction n with
  | zero => constructor <;> simp [subtotal, chunk]
  | succ n ih =>
    have e : (chunk a n).total + chi (a+n+1) = subtotal a (n+1) := by
      rw [ih.total, subtotal, subtotal, sum_range_succ]
    refine ⟨e, ?_⟩
    intro i hi
    simp only [chunk, e]
    rcases Nat.lt_or_eq_of_le hi with h|rfl
    · exact ⟨min_le_of_left_le (ih.bounded i (by omega)).1,
        le_max_of_le_left (ih.bounded i (by omega)).2⟩
    · exact ⟨min_le_right .., le_max_right ..⟩

theorem valid_blocks (k : ℕ) : (blocks k).Valid 0 (64*k) := by
  induction k with
  | zero => constructor <;> simp [subtotal,blocks]
  | succ k ih =>
    rw [blocks, Nat.mul_succ]
    exact valid_join ih (by rw [Nat.zero_add]; exact valid_chunk _ _)

theorem valid_summary (n : ℕ) : (summary n).Valid 0 n := by
  have e := valid_join (valid_blocks (n/64)) (valid_chunk (0+64*(n/64)) (n%64))
  rwa [Nat.zero_add, Nat.div_add_mod] at e

theorem period_check : (summary 3352).total = 0 ∧
    (summary 3352).high ≤ 28 ∧ -28 ≤ (summary 3352).low ∧ (summary 1676).total = 0 := by
  decide +kernel

end Bounds

theorem half_zero : subtotal 0 1676 = 0 :=
  (Bounds.valid_summary 1676).total.symm.trans Bounds.period_check.2.2.2

theorem period_zero : subtotal 0 3352 = 0 :=
  (Bounds.valid_summary 3352).total.symm.trans Bounds.period_check.1

theorem subtotal_bound (n : ℕ) : |subtotal 0 n| ≤ 28 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 3352
    · have e := (Bounds.valid_summary 3352).bounded n h
      exact abs_le.mpr ⟨Bounds.period_check.2.2.1.trans e.1, e.2.trans Bounds.period_check.2.1⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
      have e : subtotal (0+3352) k = subtotal 0 k := by
        exact sum_congr rfl fun i _ => by rw [show 0+3352+i+1 = 0+i+1+3352 by omega, periodic]
      rw [subtotal_add, period_zero, zero_add, e]
      exact ih k (by omega)

end PrimonParity.RealQuadratic
