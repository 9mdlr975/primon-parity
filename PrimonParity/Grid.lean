import PrimonParity.JetBounds

/-!
# A finite cover by closed intervals

Each cell has width 1/64. Endpoints from the two neighbouring Taylor
centres are both included, so no boundary cases are lost.
-/

namespace PrimonParity.Fixed
open Set

def cell (i : ℕ) : Box := ⟨(S/64)*i, (S/64)*(i+1)⟩

def block (k : Claim) (M : Model) (l : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => block k M l n && k.check M 25 (cell (l+n))

def On (k : Claim) (M : Model) (l u : ℕ) : Prop :=
  ∀ ⦃x : ℝ⦄, 1 ≤ x → l/64 ≤ x → x ≤ u/64 → k.trueAt M x

variable {k : Claim} {M : Model} {l r u : ℕ}

private theorem cell_valid {i : ℕ} {x : ℝ} (h : (i:ℝ)/64 ≤ x)
    (h' : x ≤ (i+1:ℝ)/64) : Holds (cell i) x := by
  have t : (↑(S/64) : ℝ) = (den:ℝ)/64 := by norm_num [S, den]
  simp only [Holds, cell, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_one, t]
  constructor
  · convert mul_le_mul_of_nonneg_left h den_real.le using 1
    ring
  · convert mul_le_mul_of_nonneg_left h' den_real.le using 1
    ring

theorem block_valid (h : l < u) (e : block k M l (u-l) = true) : On k M l u := by
  have step (n : ℕ) (hn : 0 < n) (g : block k M l n = true) : On k M l (l+n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [block, Bool.and_eq_true] at g
      intro x hx hl hu
      by_cases v : (↑(l+n) : ℝ)/64 ≤ x
      · refine Claim.valid (cell_valid v ?_) hx g.2
        simpa only [← Nat.cast_add_one, Nat.add_assoc] using hu
      · have hn' : 0 < n := Nat.pos_of_ne_zero (by intro E; subst n; exact v hl)
        exact ih hn' g.1 hx hl (le_of_not_ge v)
  simpa [Nat.add_sub_of_le h.le] using step (u-l) (by omega) e

theorem On.glue (a : On k M l r) (b : On k M r u) : On k M l u := by
  intro x hx hl hu
  rcases le_total x (r/64 : ℝ) with g|g
  · exact a hx hl g
  · exact b hx g hu

/-- A point on the decimal grid with 43 places after the decimal point. -/
noncomputable def decimal (n : ℕ) : ℝ := n / (10:ℝ)^43

theorem point_valid {n : ℕ} (hn : 10^43 ≤ n)
    (h : k.check M 60 (Box.point (n * 10^17)) = true) : k.trueAt M (decimal n) := by
  have a : (10:ℝ)^43 ≤ n := by exact_mod_cast hn
  refine Claim.valid ?_ (by unfold decimal; rw [one_le_div (by positivity)]; exact a) h
  simp only [Holds, Box.point, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
    decimal, den]
  push_cast
  constructor <;> exact le_of_eq (by ring)

end PrimonParity.Fixed
