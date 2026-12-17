import PrimonParity.EighthBounds
import PrimonParity.JetBounds

/-!
# Block certificates for the partial quadratic L-series

Each block has eight arguments and four moments. All entries are checked
against the term enclosures before the blocks can be combined.
-/

namespace PrimonParity.RealQuadratic
open Fixed Finset

/-- Numerators for the four eighth-grid sample points, interleaved with their doubles. -/
def sample : ℕ → ℕ
  | 0 => 9
  | 1 => 18
  | 2 => 14
  | 3 => 28
  | 4 => 19
  | 5 => 38
  | 6 => 32
  | _ => 64

abbrev Page := ℕ → ℕ → Box

def page (data : List Box) : Page := fun i j => lookup data (4*i + j)

def segment (a j k : ℕ) : ℕ → Box
  | 0 => Box.integer 0
  | n+1 => (segment a j k n).add (termBox (a+n) j k)

def verify (p : Page) (a n : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => decide (p (t/4) (t%4) = segment a (t%4) (sample (t/4)) n) && verify p a n t

def Good (p : Page) (a n : ℕ) : Prop := ∀ i < 8, ∀ j < 4, Holds (p i j)
  (∑ r ∈ range n, symbol.summand j (a+r) (sample i / 8))

theorem segment_valid (a j k n : ℕ) : Holds (segment a j k n)
    (∑ r ∈ range n, symbol.summand j (a+r) (k / 8)) := by
  induction n with
  | zero => rw [segment, sum_range_zero]; exact Holds.zero
  | succ n ih => rw [segment, sum_range_succ]; exact ih.add (termBox_valid _ _ _)

theorem verified {p : Page} {a n : ℕ} (h : verify p a n 32 = true) : Good p a n := by
  have e (m : ℕ) (g : verify p a n m = true) (t : ℕ) (ht : t < m) :
      p (t/4) (t%4) = segment a (t%4) (sample (t/4)) n := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [verify, Bool.and_eq_true, decide_eq_true_eq] at g
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with l|rfl
      · exact ih g.2 l
      · exact g.1
  intro i hi j hj
  have u := e 32 h (4*i+j) (by omega)
  rw [show (4*i+j)/4 = i by omega, show (4*i+j)%4 = j by omega] at u
  rw [u]
  exact segment_valid ..

def combine (p q : Page) : Page := fun i j => (p i j).add (q i j)

theorem Good.combine {p q : Page} {a n m : ℕ} (h : Good p a n) (g : Good q (a+n) m) :
    Good (combine p q) a (n+m) := by
  intro i hi j hj
  rw [sum_range_add]
  simp only [← Nat.add_assoc]
  exact (h i hi j hj).add (g i hi j hj)

def extend (p : Page) (i j : ℕ) : Box :=
  (p i j).widen (28 * (magnitude 1677 j (sample i)).hi.toNat)

def fullJet (p : Page) (i : ℕ) : Jet Box :=
  ⟨extend p i 0,extend p i 1,extend p i 2,extend p i 3⟩

theorem Good.entry {p : Page} (h : Good p 0 1676) {i j : ℕ} (hi : i < 8) (hj : j ≤ 3)
    (hs : 1 < (sample i:ℝ)/8) : Holds (extend p i j) (symbol.Lmoment j (sample i / 8)) := by
  have H := h i hi j (by omega)
  simp only [zero_add] at H
  apply H.widen
  have u := (magnitude_valid (show 0 < 1677 by decide) j (sample i)).2
  rw [Nat.cast_ofNat] at u
  have t : ((magnitude 1677 j (sample i)).hi:ℝ) ≤
      ((magnitude 1677 j (sample i)).hi.toNat:ℝ) := by exact_mod_cast Int.self_le_toNat _
  rw [Nat.cast_mul, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (moment_error hs hj) den_real.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (u.trans t) (by norm_num)

theorem Good.covers {p : Page} (h : Good p 0 1676) {i : ℕ} (hi : i < 8)
    (hs : 1 < (sample i:ℝ)/8) : Covers (fullJet p i) (symbol.Ljet (sample i / 8)) :=
  ⟨h.entry hi (by decide) hs,h.entry hi (by decide) hs,
    h.entry hi (by decide) hs,h.entry hi (by decide) hs⟩

end PrimonParity.RealQuadratic
