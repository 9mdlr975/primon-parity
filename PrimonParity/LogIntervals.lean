import PrimonParity.LogJets

/-!
# Integer enclosures for logarithmic derivatives
-/

namespace PrimonParity.Fixed

def Box.invPos (a : Box) : Box := ⟨S*S/a.hi, S*S/a.lo+1⟩
def Box.quot (a b : Box) := a.mul b.invPos
def Box.cube (a : Box) := (a.mul a).mul a

namespace Holds
variable {a b : Box} {x y : ℝ}

theorem invPos (h : Holds a x) (ha : a.pos = true) : Holds a.invPos x⁻¹ := by
  have l : (0:ℤ) < a.lo := of_decide_eq_true ha
  have hl : (0:ℝ) < a.lo := by exact_mod_cast l
  have u : (0:ℤ) < a.hi := by exact_mod_cast hl.trans_le (h.1.trans h.2)
  have d := den_real
  have e := h.pos ha
  have eq : (den:ℝ)*x⁻¹ = (den:ℝ)*den/(den*x) := by field_simp
  have A := (Box.div_round (S*S) u).1
  have B := (Box.div_round (S*S) l).2
  simp only [Holds, Box.invPos, eq, Int.cast_add, Int.cast_one]
  rw [Int.cast_mul, S, Int.cast_natCast] at A B
  exact ⟨A.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h.2),
    (div_le_div_of_nonneg_left (by positivity) hl h.1).trans B⟩

theorem quot (h : Holds a x) (k : Holds b y) (hb : b.pos = true) :
    Holds (a.quot b) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul (k.invPos hb)

theorem cube (h : Holds a x) : Holds a.cube (x^3) := by
  rw [pow_succ]
  exact h.square.mul h

theorem scale₂ (h : Holds a x) : Holds (a.scale 2) (2*x) := by
  simpa only [Nat.cast_ofNat] using h.scale 2

theorem scale₃ (h : Holds a x) : Holds (a.scale 3) (3*x) := by
  simpa only [Nat.cast_ofNat] using h.scale 3

end Holds

structure Derivatives where
  d : Box
  e : Box
  f : Box

def logBox (a : Jet Box) : Derivatives :=
  let p := a.d.quot a.v
  let q := a.e.quot a.v
  ⟨p, q - p*p, a.f.quot a.v - q.scale 3*p + p.cube.scale 2⟩

def Derivatives.sub (a b : Derivatives) : Derivatives :=
  ⟨a.d - b.d,a.e - b.e,a.f - b.f⟩

def Derivatives.combo (a : Derivatives) (s : Box) : Box :=
  a.d + s.scale 2*a.e + s*s*a.f

structure BoundsD (a : Derivatives) (x : Jet ℝ) : Prop where
  d : Holds a.d x.d
  e : Holds a.e x.e
  f : Holds a.f x.f

theorem Covers.logBox {a : Jet Box} {x : Jet ℝ} (h : Covers a x) (v : a.v.pos = true) :
    BoundsD (Fixed.logBox a) x.logarithm := by
  have p := h.d.quot h.v v
  have q := h.e.quot h.v v
  exact ⟨p, q.sub p.square, ((h.f.quot h.v v).sub (q.scale₃.mul p)).add p.cube.scale₂⟩

theorem BoundsD.sub {a b : Derivatives} {x y : Jet ℝ} (h : BoundsD a x) (k : BoundsD b y) :
    BoundsD (a.sub b) (x.sub y) := ⟨h.d.sub k.d, h.e.sub k.e, h.f.sub k.f⟩

theorem BoundsD.combo {a : Derivatives} {x : Jet ℝ} (h : BoundsD a x)
    {b : Box} {s : ℝ} (e : Holds b s) : Holds (a.combo b) (x.combo s) :=
  (h.d.add (e.scale₂.mul h.e)).add (e.square.mul h.f)

def rationalBounds (b : Box) : Derivatives :=
  (logBox (right .rational b 25)).sub (logBox (left .rational b 25))

def validInput (b : Box) :=
  allowed b 25 && (right .rational b 25).v.pos && (left .rational b 25).v.pos

theorem rational_valid {b : Box} {x : ℝ} (h : Holds b x) (hx : 1 < x)
    (e : validInput b = true) : BoundsD (rationalBounds b) (rationalPrimes.oddPowers.jet3 x) := by
  simp only [validInput,Bool.and_eq_true] at e
  have H := pair_ok .rational h hx.le e.1.1
  rw [Prefix.odd_jet hx]
  exact (H.2.logBox e.1.2).sub (H.1.logBox e.2)

end PrimonParity.Fixed
