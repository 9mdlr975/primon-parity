import PrimonParity.Dyadic
import PrimonParity.PrefixDichotomy

/-!
# Verification rules for a grid in prime count and inverse temperature
-/

namespace PrimonParity.Prefix.Cache
open Fixed

def xTest (v w r low : Box) :=
  (v*low.cube - (r*v - w*w)).pos

theorem xTest_valid {v w r low : Box} {V W R L : ℝ}
    (a : Holds v V) (b : Holds w W) (c : Holds r R) (d : Holds low L)
    (h : xTest v w r low = true) : R*V - W^2 < L^3*V := by
  have e := ((a.mul d.cube).sub ((c.mul a).sub b.square)).pos h
  rw [mul_comm (L^3)]
  exact sub_pos.mp e

def negTest (v w m : Box) :=
  ((one + m*m)*(v*v) - (one-m*m)*w).negative

theorem negTest_valid {v w m : Box} {V W M : ℝ}
    (a : Holds v V) (b : Holds w W) (c : Holds m M)
    (h : negTest v w m = true) : indicator M V W < 0 :=
  (((Holds.one.add c.square).mul a.square).sub ((Holds.one.sub c.square).mul b)).negative h

def passes (cold : Bool) (xs ys : List ℕ) (k : ℕ) :=
  let x := eval xs k
  let y := eval ys k
  (if cold && k == 32 then false else xTest x.v x.w x.r y.v) || negTest x.v y.w y.m

def finiteCheck (cold : Bool) (xs ys : List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => finiteCheck cold xs ys n && passes cold xs ys (n+2)

def FiniteBand (cold : Bool) (n t u : ℕ) : Prop :=
  ∀ ⦃b : ℝ⦄, arg t ≤ b → b ≤ arg u → ∀ ⦃k⦄, 2 ≤ k → k ≤ n →
    safe k b ∧ (cold = true → k = 32 → score k b < 0)

variable {xs ys : List ℕ} {n t u l : ℕ} {cold : Bool}

theorem finite_pass (x : ValidRow t xs n) (y : ValidRow u ys n)
    (e : finiteCheck cold xs ys (n-1) = true) : FiniteBand cold n t u := by
  have H (r : ℕ) (h : finiteCheck cold xs ys r = true) (k : ℕ) (hk : 2 ≤ k) (h' : k ≤ r+1) :
      passes cold xs ys k = true := by
    induction r with
    | zero => omega
    | succ r ih =>
      rw [finiteCheck,Bool.and_eq_true] at h
      rcases Nat.lt_or_eq_of_le h' with a|a
      · exact ih h.1 (by omega)
      · exact a.symm ▸ h.2
  intro b hb hu k hk hn
  have m := eval_valid x hn
  have p := eval_valid y hn
  have h := H _ e k hk (by omega)
  simp only [passes,Bool.or_eq_true] at h
  rcases h with h|h
  · split at h
    · contradiction
    next g =>
      exact ⟨Or.inl (rectangle (by omega : 0 < k) (arg_pos x.2.1) le_rfl le_rfl hb hu
        (xTest_valid m.v m.w m.r p.v h)),fun a j => False.elim (g (by simp [a,j]))⟩
  · have N := negative_rectangle (by omega : 0 < k) (arg_pos x.2.1) le_rfl le_rfl hb hu
      (negTest_valid m.v p.w p.m h)
    exact ⟨Or.inr N, fun _ _ => N⟩

theorem FiniteBand.join (a : FiniteBand cold n t l) (d : FiniteBand cold n l u) :
    FiniteBand cold n t u := by
  intro b h g
  rcases le_total b (arg l) with e|e
  · exact a h e
  · exact d e g

def point (t : ℕ) := Box.point ((Fixed.S/256)*t)

theorem point_ok (t : ℕ) : Holds (point t) (arg t) := by
  simp only [Holds, point, Box.point, arg, Int.cast_mul, Int.cast_natCast,
    show (↑(Fixed.S/256):ℝ) = (den:ℝ)/256 by norm_num [Fixed.S,den]]
  constructor <;> exact le_of_eq (by ring)

def largeCheck (t n : ℕ) (ys : List ℕ) :=
  let z := rationalBounds (point t)
  validInput (point t) && xTest z.d.neg z.e z.f.neg (eval ys n).v

def LargeBand (n t u : ℕ) : Prop :=
  ∀ ⦃b : ℝ⦄, arg t ≤ b → b ≤ arg u → ∀ ⦃k⦄, n ≤ k → transverse k b

theorem large_pass (y : ValidRow u ys n) (hn : 0 < n) (ht : 256 < t)
    (h : largeCheck t n ys = true) : LargeBand n t u := by
  have h₁ : 1 < arg t := by rw [arg,one_lt_div (by norm_num)]; exact_mod_cast ht
  rw [largeCheck,Bool.and_eq_true] at h
  have a := rational_valid (point_ok t) h₁ h.1
  have e := xTest_valid a.d.neg a.e a.f.neg (eval_valid y le_rfl).v h.2
  simp only [Spectrum.jet3,neg_neg] at e
  let Q := rationalPrimes.oddPowers
  have hv : 0 < Q.moment 1 (arg t) := by
    have q := moment_le 1 h₁ 1
    rw [← V_eq _ (zero_lt_one.trans h₁)] at q
    exact (V_pos (by decide) (zero_lt_one.trans h₁)).trans_le q
  have d := (var_iff hv).mpr e
  intro b hb hu k hk
  have h₀ := zero_lt_one.trans (h₁.trans_le hb)
  let z := Q.moment 2 (arg t) / Q.moment 1 (arg t)
  apply via_center (hn.trans_le hk) h₀ z
  have v := (V_anti n h₀ hu).trans (V_mono h₀ hk)
  exact ((X_le k (h₁.trans_le hb) z).trans (Q.center_anti h₁ hb z)).trans_lt
    (d.trans_le (pow_le_pow_left₀ (V_pos hn (arg_pos y.2.1)).le v 3))

theorem LargeBand.join (a : LargeBand n t l) (d : LargeBand n l u) : LargeBand n t u := by
  intro b h g
  rcases le_total b (arg l) with e|e
  · exact a h e
  · exact d e g

end PrimonParity.Prefix.Cache
