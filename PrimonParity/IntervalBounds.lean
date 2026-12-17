import PrimonParity.LogBounds

/-!
# Kernel-computable fixed-point intervals

Endpoints are signed integers in units of 10^(-60). The endpoints need no
normalization. `Holds` is the specification of an enclosure. The computation
rules below come with their real-number semantics, including outward rounding.
-/

namespace PrimonParity.Fixed

structure Box where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

def Holds (a : Box) (x : ℝ) := (a.lo : ℝ) ≤ den*x ∧ (den:ℝ)*x ≤ a.hi

def S : ℤ := den

theorem S_pos : 0 < S := by unfold S; exact_mod_cast den_pos

namespace Box

def point (n : ℤ) : Box := ⟨n,n⟩
def integer (n : ℤ) : Box := point (S*n)
def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : Box) : Box := a.add b.neg
def widen (a : Box) (r : ℕ) : Box := ⟨a.lo - r, a.hi + r⟩

def mul (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lh := a.lo*b.hi
  let hl := a.hi*b.lo
  let hh := a.hi*b.hi
  ⟨min (min ll lh) (min hl hh) / S, max (max ll lh) (max hl hh) / S + 1⟩

def scale (n : ℕ) (a : Box) : Box := ⟨n*a.lo,n*a.hi⟩
def divNat (a : Box) (n : ℕ) : Box := ⟨a.lo / n, a.hi / n + 1⟩

def pos (a : Box) : Bool := decide (0 < a.lo)
def negative (a : Box) : Bool := decide (a.hi < 0)

theorem div_round (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (↑(a / b) : ℝ) ≤ (a:ℝ) / b ∧ (a:ℝ) / b ≤ ↑(a/b) + 1 := by
  have b' : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ b', div_le_iff₀ b']
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',
    by exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le⟩

private theorem lower {l a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d)
    (ac : l ≤ a*c) (ad : l ≤ a*d) (bc : l ≤ b*c) (bd : l ≤ b*d) : l ≤ x*y := by
  rcases le_total 0 y with hy|hy
  · apply le_trans _ (mul_le_mul_of_nonneg_right ha hy)
    rcases le_total 0 a with h|h
    · exact ac.trans (mul_le_mul_of_nonneg_left hc h)
    · exact ad.trans (mul_le_mul_of_nonpos_left hd h)
  · apply le_trans _ (mul_le_mul_of_nonpos_right hb hy)
    rcases le_total 0 b with h|h
    · exact bc.trans (mul_le_mul_of_nonneg_left hc h)
    · exact bd.trans (mul_le_mul_of_nonpos_left hd h)

theorem product_bounds {a b c d x y : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hc : c ≤ y) (hd : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  constructor
  · exact lower ha hb hc hd (inf_le_of_left_le inf_le_left) (inf_le_of_left_le inf_le_right)
      (inf_le_of_right_le inf_le_left) (inf_le_of_right_le inf_le_right)
  · rw [← neg_le_neg_iff, ← neg_mul]
    apply lower (neg_le_neg hb) (neg_le_neg ha) hc hd
    · rw [neg_mul, neg_le_neg_iff]
      exact le_sup_of_le_right le_sup_left
    · rw [neg_mul, neg_le_neg_iff]
      exact le_sup_of_le_right le_sup_right
    · rw [neg_mul, neg_le_neg_iff]
      exact le_sup_of_le_left le_sup_left
    · rw [neg_mul, neg_le_neg_iff]
      exact le_sup_of_le_left le_sup_right

end Box

namespace Holds

variable {a b : Box} {x y : ℝ}

theorem integer (z : ℤ) : Holds (Box.integer z) z := by
  simp [Holds, Box.integer, Box.point, S]

theorem zero : Holds (Box.integer 0) 0 := by simpa using integer 0

theorem one : Holds (Box.integer 1) 1 := by simpa using integer 1

theorem point (z : ℤ) : Holds (Box.point z) (z / (den:ℝ)) := by
  simp [Holds, Box.point, mul_div_cancel₀ _ den_real.ne']

theorem neg (h : Holds a x) : Holds a.neg (-x) := by
  simp only [Holds, Box.neg, Int.cast_neg, mul_neg, neg_le_neg_iff]
  exact h.symm

theorem add (h : Holds a x) (k : Holds b y) : Holds (a.add b) (x+y) := by
  simp only [Holds, Box.add, Int.cast_add, mul_add]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

theorem sub (h : Holds a x) (k : Holds b y) : Holds (a.sub b) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem scale (h : Holds a x) (n : ℕ) : Holds (a.scale n) (n*x) := by
  simp only [Holds, Box.scale, Int.cast_mul, Int.cast_natCast, mul_left_comm (den:ℝ) (n:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by positivity), mul_le_mul_of_nonneg_left h.2 (by positivity)⟩

theorem divNat (h : Holds a x) {n : ℕ} (hn : 0 < n) : Holds (a.divNat n) (x/n) := by
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  have l := (Box.div_round a.lo hp).1
  have u := (Box.div_round a.hi hp).2
  simp only [Int.cast_natCast] at l u
  simp only [Holds, Box.divNat, Int.cast_add, Int.cast_one, ← mul_div_assoc]
  exact ⟨l.trans (div_le_div_of_nonneg_right h.1 (by positivity)),
    (div_le_div_of_nonneg_right h.2 (by positivity)).trans u⟩

theorem mul (h : Holds a x) (k : Holds b y) : Holds (a.mul b) (x*y) := by
  have p := Box.product_bounds h.1 h.2 k.1 k.2
  have e : (den:ℝ)*(x*y) = ((den:ℝ)*x * (den*y)) / den := by have := den_real; field_simp
  unfold Holds Box.mul
  dsimp only
  rw [e, Int.cast_add, Int.cast_one]
  constructor
  · refine (Box.div_round _ S_pos).1.trans ?_
    simp only [S, Int.cast_min, Int.cast_mul, Int.cast_natCast]
    exact div_le_div_of_nonneg_right p.1 den_real.le
  · apply le_trans _ (Box.div_round _ S_pos).2
    simp only [S, Int.cast_max, Int.cast_mul, Int.cast_natCast]
    exact div_le_div_of_nonneg_right p.2 den_real.le

theorem square (h : Holds a x) : Holds (a.mul a) (x^2) := by rw [sq]; exact h.mul h

theorem widen (h : Holds a x) {r : ℕ} (k : (den:ℝ) * |y-x| ≤ r) :
    Holds (a.widen r) y := by
  rw [← abs_of_pos den_real, ← abs_mul, abs_le] at k
  simp only [Holds, Box.widen, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  constructor <;> linarith only [k.1, k.2, h.1, h.2]

theorem pos (h : Holds a x) (k : a.pos = true) : 0 < x := by
  have ha : (0:ℝ) < a.lo := by exact_mod_cast (of_decide_eq_true k : (0:ℤ) < a.lo)
  exact pos_of_mul_pos_right (ha.trans_le h.1) den_real.le

theorem negative (h : Holds a x) (k : a.negative = true) : x < 0 := by
  have ha : (a.hi:ℝ) < 0 := by exact_mod_cast (of_decide_eq_true k : a.hi < 0)
  exact neg_of_mul_neg_right (h.2.trans_lt ha) den_real.le

end Holds
end PrimonParity.Fixed
