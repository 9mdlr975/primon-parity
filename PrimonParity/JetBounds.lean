import PrimonParity.Models
import PrimonParity.Tables

/-!
# Interval evaluation of the regular numerator
-/

namespace PrimonParity.Fixed

instance : Add Box := ⟨Box.add⟩
instance : Sub Box := ⟨Box.sub⟩
instance : Mul Box := ⟨Box.mul⟩

/-- Componentwise enclosure of an ordinary jet. -/
structure Covers (a : Jet Box) (x : Jet ℝ) : Prop where
  v : Holds a.v x.v
  d : Holds a.d x.d
  e : Holds a.e x.e
  f : Holds a.f x.f

theorem Holds.double {a : Box} {x : ℝ} (h : Holds a x) : Holds (Jet.double a) (Jet.double x) :=
  h.add h

theorem Holds.triple {a : Box} {x : ℝ} (h : Holds a x) : Holds (Jet.triple a) (Jet.triple x) :=
  (h.add h).add h

namespace Covers
variable {a b : Jet Box} {x y : Jet ℝ}

theorem times (h : Covers a x) (k : Covers b y) : Covers (a.times b) (x.times y) :=
  ⟨h.v.mul k.v, (h.d.mul k.v).add (h.v.mul k.d),
   ((h.e.mul k.v).add (h.d.mul k.d).double).add (h.v.mul k.e),
   (((h.f.mul k.v).add (h.e.mul k.d).triple).add (h.d.mul k.e).triple).add (h.v.mul k.f)⟩

theorem sub (h : Covers a x) (k : Covers b y) : Covers (a.sub b) (x.sub y) :=
  ⟨h.v.sub k.v, h.d.sub k.d, h.e.sub k.e, h.f.sub k.f⟩

theorem twice (h : Covers a x) : Covers a.twice x.twice :=
  ⟨h.v.double,h.d.double,h.e.double,h.f.double⟩

theorem dilate (h : Covers a x) : Covers a.dilate x.dilate :=
  ⟨h.v, h.d.double, h.e.double.double, h.f.double.double.double⟩

theorem wr (h : Covers a x) (k : Covers b y) : Holds (a.wr b) (x.wr y) :=
  (h.d.mul k.v).sub (h.v.mul k.d)

theorem wr₁ (h : Covers a x) (k : Covers b y) : Holds (a.wr₁ b) (x.wr₁ y) :=
  (h.e.mul k.v).sub (h.v.mul k.e)

theorem wr₂ (h : Covers a x) (k : Covers b y) : Holds (a.wr₂ b) (x.wr₂ y) :=
  (((h.f.mul k.v).add (h.e.mul k.d)).sub (h.d.mul k.e)).sub (h.v.mul k.f)

theorem den (h : Covers a x) (k : Covers b y) : Holds (a.den b) (x.den y) :=
  (k.v.mul k.v).sub (h.v.mul h.v)

theorem den₁ (h : Covers a x) (k : Covers b y) : Holds (a.den₁ b) (x.den₁ y) :=
  ((k.v.mul k.d).sub (h.v.mul h.d)).double

theorem den₂ (h : Covers a x) (k : Covers b y) : Holds (a.den₂ b) (x.den₂ y) :=
  (((k.d.mul k.d).add (k.v.mul k.e)).sub ((h.d.mul h.d).add (h.v.mul h.e))).double

theorem num (h : Covers a x) (k : Covers b y) : Holds (a.num b) (x.num y) :=
  ((h.wr₁ k).mul (h.den k)).sub ((h.wr k).mul (h.den₁ k))

theorem slope (h : Covers a x) (k : Covers b y) : Holds (a.slope b) (x.slope y) :=
  ((h.wr₂ k).mul (h.den k)).sub ((h.wr k).mul (h.den₂ k))

end Covers

def oneJet : Jet Box := ⟨Box.integer 1, Box.integer 0, Box.integer 0, Box.integer 0⟩

theorem one_covers : Covers oneJet ⟨1,0,0,0⟩ :=
  ⟨Holds.one, Holds.zero, Holds.zero, Holds.zero⟩

/-- Nearest integer to the midpoint. -/
def center (b : Box) : ℕ := ((b.lo + b.hi + S) / (2*S)).toNat

def fits (b : Box) : Bool :=
  let c := (center b : ℤ)
  decide (S*(2*c-1) ≤ 2*b.lo) && decide (2*b.hi ≤ S*(2*c+1))

theorem fits_valid {b : Box} {x : ℝ} (h : Holds b x) (e : fits b = true) :
    |x - center b| ≤ 1/2 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at e
  have l : (den:ℝ)*(2*(center b:ℝ)-1) ≤ 2*(b.lo:ℝ) := by
    unfold S at e
    exact_mod_cast e.1
  have u : 2*(b.hi:ℝ) ≤ (den:ℝ)*(2*(center b:ℝ)+1) := by
    unfold S at e
    exact_mod_cast e.2
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ den_real <;> linarith [h.1, h.2]

def dataBox (b : Box) (n : ℕ) (F : Family) : Jet Box :=
  let a := center b
  let t := cached F a
  let h := b.sub (Box.integer a)
  ⟨enclose t h 0 n, enclose t h 1 n, enclose t h 2 n, enclose t h 3 n⟩

theorem data_ok {b : Box} {x : ℝ} {n : ℕ} (h : Holds b x) (hx : 1 ≤ x) (e : fits b = true)
    (hn : 0 < n) (hu : n ≤ 60) (F : Family) : Covers (dataBox b n F) (Model.data F x) := by
  have H : Holds (b.sub (Box.integer (center b))) (x - center b) := by
    simpa only [Int.cast_natCast] using h.sub (Holds.integer (center b))
  have d (j) (hj : j ≤ 3) :=
    enclose_valid (cached_valid F (center b)) H hj hn hu hx (fits_valid h e)
  exact ⟨d 0 (by decide), d 1 (by decide), d 2 (by decide), d 3 le_rfl⟩

def left (M : Model) (b : Box) (n : ℕ) : Jet Box :=
  let d := oneJet.sub (dataBox b n .two).twice
  (d.times d).times (M.factor (dataBox (b.add b) n)).dilate

def right (M : Model) (b : Box) (n : ℕ) : Jet Box :=
  let r := M.factor (dataBox b n)
  (r.times r).times (oneJet.sub (dataBox (b.add b) n .two).twice).dilate

def allowed (b : Box) (n : ℕ) : Bool :=
  fits b && fits (b.add b) && decide (0 < n) && decide (n ≤ 60)

theorem pair_ok (M : Model) {b : Box} {x : ℝ} {n : ℕ} (h : Holds b x) (hx : 1 ≤ x)
    (e : allowed b n = true) :
    Covers (left M b n) (M.A x) ∧ Covers (right M b n) (M.B x) := by
  simp only [allowed, Bool.and_eq_true, decide_eq_true_eq] at e
  have g := data_ok h hx e.1.1.1 e.1.2 e.2
  have d := data_ok (show Holds (b.add b) (2*x) by rw [two_mul]; exact h.add h)
    (by linarith : 1 ≤ 2*x) e.1.1.2 e.1.2 e.2
  have r : Covers (M.factor (dataBox b n)) (M.R x) := by
    cases M
    · exact g .eta
    · exact (g .eta).times (g .chi4)
  have t : Covers (M.factor (dataBox (b.add b) n)) (M.R (2*x)) := by
    cases M
    · exact d .eta
    · exact (d .eta).times (d .chi4)
  have u := one_covers.sub (g .two).twice
  exact ⟨(u.times u).times t.dilate, (r.times r).times (one_covers.sub (d .two).twice).dilate⟩

inductive Claim where
  | positive
  | negative
  | decreasing

def Claim.check (k : Claim) (M : Model) (n : ℕ) (b : Box) : Bool :=
  allowed b n &&
    let a := left M b n
    let r := right M b n
    match k with
    | .positive => (a.num r).pos
    | .negative => (a.num r).negative
    | .decreasing => (a.slope r).negative

def Claim.trueAt (k : Claim) (M : Model) (x : ℝ) : Prop :=
  match k with
  | .positive => 0 < M.score x
  | .negative => M.score x < 0
  | .decreasing => M.gradient x < 0

theorem Claim.valid {k : Claim} {M : Model} {n : ℕ} {b : Box} {x : ℝ}
    (h : Holds b x) (hx : 1 ≤ x) (e : k.check M n b = true) : k.trueAt M x := by
  rw [Claim.check, Bool.and_eq_true] at e
  obtain ⟨l,r⟩ := pair_ok M h hx e.1
  cases k
  · exact (l.num r).pos e.2
  · exact (l.num r).negative e.2
  · exact (l.slope r).negative e.2

end PrimonParity.Fixed
