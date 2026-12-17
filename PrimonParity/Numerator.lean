import PrimonParity.Thermodynamics

/-!
# A regular numerator for the reversal

If m = A/B, the contrast derivative is 2W/H where W = A'B − AB'
and H = B² − A². The sign test W'H − WH' is free of divisions.
Its derivative simplifies to W''H − WH''. These cancellations are
important near both ends of the temperature range.
-/

namespace PrimonParity

/-- Values and three ordinary derivatives, without factorial weights. -/
structure Jet (α : Type) where
  v : α
  d : α
  e : α
  f : α

namespace Jet
variable {α : Type} [Add α] [Sub α] [Mul α]

def double (a : α) := a+a
def triple (a : α) := a+a+a

def times (a b : Jet α) : Jet α where
  v := a.v * b.v
  d := a.d * b.v + a.v * b.d
  e := a.e * b.v + double (a.d * b.d) + a.v * b.e
  f := a.f * b.v + triple (a.e * b.d) + triple (a.d * b.e) + a.v * b.f

def sub (a b : Jet α) : Jet α := ⟨a.v-b.v, a.d-b.d, a.e-b.e, a.f-b.f⟩

def twice (a : Jet α) : Jet α := ⟨double a.v, double a.d, double a.e, double a.f⟩

def dilate (a : Jet α) : Jet α :=
  ⟨a.v, double a.d, double (double a.e), double (double (double a.f))⟩

def wr (a b : Jet α) := a.d*b.v - a.v*b.d
def wr₁ (a b : Jet α) := a.e*b.v - a.v*b.e
def wr₂ (a b : Jet α) := a.f*b.v + a.e*b.d - a.d*b.e - a.v*b.f

def den (a b : Jet α) := b.v*b.v - a.v*a.v
def den₁ (a b : Jet α) := double (b.v*b.d - a.v*a.d)
def den₂ (a b : Jet α) := double (b.d*b.d + b.v*b.e - (a.d*a.d + a.v*a.e))

def num (a b : Jet α) := wr₁ a b * den a b - wr a b * den₁ a b
def slope (a b : Jet α) := wr₂ a b * den a b - wr a b * den₂ a b

end Jet

open Jet Filter Topology Real

structure Tracks (A : ℝ → Jet ℝ) (x : ℝ) : Prop where
  first : HasDerivAt (fun t => (A t).v) (A x).d x
  second : HasDerivAt (fun t => (A t).d) (A x).e x
  third : HasDerivAt (fun t => (A t).e) (A x).f x

namespace Tracks

variable {A B : ℝ → Jet ℝ} {x : ℝ}

theorem times (a : Tracks A x) (b : Tracks B x) :
    Tracks (fun t => (A t).times (B t)) x := by
  refine ⟨a.first.fun_mul b.first, ?_, ?_⟩
  · have h := (a.second.fun_mul b.first).fun_add (a.first.fun_mul b.second)
    convert! h using 1
    simp only [Jet.times, double]
    ring
  · have m := a.second.fun_mul b.second
    have h := ((a.third.fun_mul b.first).fun_add (m.fun_add m)).fun_add (a.first.fun_mul b.third)
    convert! h using 1
    simp only [Jet.times, triple]
    ring

theorem sub (a : Tracks A x) (b : Tracks B x) :
    Tracks (fun t => (A t).sub (B t)) x :=
  ⟨a.first.fun_sub b.first, a.second.fun_sub b.second, a.third.fun_sub b.third⟩

theorem twice (a : Tracks A x) : Tracks (fun t => (A t).twice) x :=
  ⟨a.first.fun_add a.first, a.second.fun_add a.second, a.third.fun_add a.third⟩

theorem dilate (a : Tracks A (2*x)) : Tracks (fun t => (A (2*t)).dilate) x := by
  have m : HasDerivAt (fun t => 2*t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have d := a.first.comp x m
  have e := a.second.comp x m
  have f := a.third.comp x m
  rw [mul_two] at d e f
  exact ⟨d, e.fun_add e, (f.fun_add f).fun_add (f.fun_add f)⟩

theorem constant (v x : ℝ) : Tracks (fun _ => ⟨v,0,0,0⟩) x :=
  ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _⟩

theorem wr_deriv (a : Tracks A x) (b : Tracks B x) :
    HasDerivAt (fun t => wr (A t) (B t)) (wr₁ (A x) (B x)) x := by
  convert! (a.second.fun_mul b.first).fun_sub (a.first.fun_mul b.second) using 1
  unfold wr₁
  ring

theorem wr₁_deriv (a : Tracks A x) (b : Tracks B x) :
    HasDerivAt (fun t => wr₁ (A t) (B t)) (wr₂ (A x) (B x)) x := by
  convert! (a.third.fun_mul b.first).fun_sub (a.first.fun_mul b.third) using 1
  unfold wr₂
  ring

theorem den_deriv (a : Tracks A x) (b : Tracks B x) :
    HasDerivAt (fun t => den (A t) (B t)) (den₁ (A x) (B x)) x := by
  convert! (b.first.fun_mul b.first).fun_sub (a.first.fun_mul a.first) using 1
  unfold den₁ double
  ring

theorem den₁_deriv (a : Tracks A x) (b : Tracks B x) :
    HasDerivAt (fun t => den₁ (A t) (B t)) (den₂ (A x) (B x)) x := by
  have d := (b.first.fun_mul b.second).fun_sub (a.first.fun_mul a.second)
  exact d.fun_add d

theorem num_deriv (a : Tracks A x) (b : Tracks B x) :
    HasDerivAt (fun t => num (A t) (B t)) (Jet.slope (A x) (B x)) x := by
  convert! ((a.wr₁_deriv b).fun_mul (a.den_deriv b)).fun_sub
    ((a.wr_deriv b).fun_mul (a.den₁_deriv b)) using 1
  unfold Jet.slope
  ring

theorem den_ne {m : ℝ} (e : m = (A x).v / (B x).v)
    (hm : m ∈ Set.Ioo 0 1) (hb : (B x).v ≠ 0) : den (A x) (B x) ≠ 0 := by
  have g : den (A x) (B x) = (B x).v^2 * (1-m^2) := by
    rw [e, den]
    field_simp
  rw [g]
  exact mul_ne_zero (pow_ne_zero _ hb)
    (sub_pos.mpr (pow_lt_one₀ hm.1.le hm.2 (by decide))).ne'

theorem contrast_deriv {m : ℝ → ℝ} (a : Tracks A x) (b : Tracks B x)
    (e : m =ᶠ[𝓝 x] (fun t => (A t).v / (B t).v))
    (hm : m x ∈ Set.Ioo 0 1) (hb : (B x).v ≠ 0) :
    HasDerivAt (contrast m) (2 * wr (A x) (B x) / den (A x) (B x)) x := by
  have E : m x = (A x).v / (B x).v := e.eq_of_nhds
  have d := (a.first.div b.first hb).congr_of_eventuallyEq e
  have p := (hasDerivAt_const x (1:ℝ)).fun_add d
  have q := (hasDerivAt_const x (1:ℝ)).fun_sub d
  have m₁ : 1 + m x ≠ 0 := by linarith [hm.1]
  have m₂ := (sub_pos.mpr hm.2).ne'
  have D' : den (A x) (B x) = (B x).v^2 * ((1+m x)*(1-m x)) := by
    rw [E, den]
    field_simp
    ring
  rw [D', wr]
  convert! (p.log m₁).fun_sub (q.log m₂) using 1
  field_simp
  ring

end Tracks

/-- A regular representation of the order parameter by a quotient of
two jets on the half-line. -/
structure Chart (Z : ℝ → ℝ) (c : ℝ) (A B : ℝ → Jet ℝ) : Prop where
  left : ∀ ⦃x⦄, c < x → Tracks A x
  right : ∀ ⦃x⦄, c < x → Tracks B x
  repr : ∀ ⦃x⦄, c < x → orderParam Z x = (A x).v / (B x).v
  nonzero : ∀ ⦃x⦄, c < x → (B x).v ≠ 0
  regular : ∀ ⦃x⦄, c < x → Regular Z x

namespace Chart
variable {Z : ℝ → ℝ} {c x : ℝ} {A B : ℝ → Jet ℝ} (H : Chart Z c A B)
include H

theorem first (hx : c < x) :
    HasDerivAt (contrast (orderParam Z)) (2 * wr (A x) (B x) / den (A x) (B x)) x :=
  (H.left hx).contrast_deriv (H.right hx) ((lt_mem_nhds hx).mono fun _ h => H.repr h)
    ⟨(H.regular hx).mass_pos, (H.regular hx).lt⟩ (H.nonzero hx)

theorem identity (hx : c < x) (a : Statistics) :
    deltaC (sectors Z a) x = (2*x^2 / den (A x) (B x)^2) * num (A x) (B x) := by
  have D := Tracks.den_ne (H.repr hx) ⟨(H.regular hx).mass_pos, (H.regular hx).lt⟩ (H.nonzero hx)
  have e := (((H.left hx).wr_deriv (H.right hx)).const_mul 2).div
    ((H.left hx).den_deriv (H.right hx)) D
  have h : deriv (contrast (orderParam Z)) =ᶠ[𝓝 x]
      (fun t => 2 * wr (A t) (B t) / den (A t) (B t)) :=
    (lt_mem_nhds hx).mono fun _ g => (H.first g).deriv
  rw [deltaC_eq (H.regular hx), h.deriv_eq]
  have e' := e.deriv
  simp only [Pi.div_def] at e'
  rw [e', num]
  ring

theorem sign (hx : c < x) (h₀ : 0 < x) (a : Statistics) :
    SignType.sign (deltaC (sectors Z a) x) = SignType.sign (num (A x) (B x)) := by
  have D := Tracks.den_ne (H.repr hx) ⟨(H.regular hx).mass_pos, (H.regular hx).lt⟩ (H.nonzero hx)
  rw [H.identity hx, sign_mul, sign_pos (div_pos (mul_pos (by norm_num) (pow_pos h₀ _))
    (sq_pos_of_ne_zero D)), one_mul]

end Chart
end PrimonParity
