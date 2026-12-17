import PrimonParity.LocalMoments

/-!
# Continuous dependence on local quadratic splitting

The profile variable lists inert (−1), ramified (0), and split (+1)
behaviour in increasing prime order. The formulas also make sense on
all integral sequences. Only the three indicated values will be used.
-/

noncomputable section
open Real Filter Topology Set
namespace PrimonParity.RealFamily
open Prefix Selection

abbrev Config := ℕ → ℤ

def part (s : Config) (j : ℕ) (b : ℝ) (i : ℕ) :=
  (if s i = -1 then 2^j * mode j (2*b) i else mode j b i) +
    if s i = 1 then mode j b i else 0

def totalMode (s : Config) (j : ℕ) (b : ℝ) := ∑' i, part s j b i

def biasOf (s : Config) (b : ℝ) := exp (-totalMode s 0 b)

def scoreOf (s : Config) (b : ℝ) := indicator (biasOf s b) (totalMode s 1 b) (totalMode s 2 b)

variable {b : ℝ} {s : Config}

theorem part_pos (s : Config) (j i : ℕ) (hb : 1 < b) : 0 ≤ part s j b i := by
  have h := mode_nn i j (zero_lt_one.trans hb)
  have g := mode_nn i j (show 0 < 2*b by linarith)
  unfold part
  split_ifs <;> positivity

private theorem majorant (s : Config) (j i : ℕ) (hb : 1 < b) :
    ‖part s j b i‖ ≤ 2 * mode j b i + 2^j * mode j (2*b) i := by
  rw [Real.norm_of_nonneg (part_pos s j i hb)]
  have h := mode_nn i j (zero_lt_one.trans hb)
  have g := mul_nonneg (by positivity : (0:ℝ) ≤ 2^j)
    (mode_nn i j (show 0 < 2*b by linarith))
  unfold part
  split_ifs <;> linarith

private theorem summable_majorant (j : ℕ) (hb : 1 < b) :
    Summable (fun i => 2 * mode j b i + 2^j * mode j (2*b) i) :=
  ((mode_sum hb j).summable.mul_left 2).add
    ((mode_sum (by linarith : 1 < 2*b) j).summable.mul_left _)

theorem part_sum (s : Config) (j : ℕ) (hb : 1 < b) :
    HasSum (part s j b) (totalMode s j b) :=
  (Summable.of_norm_bounded (summable_majorant j hb) (fun i => majorant s j i hb)).hasSum

theorem mode_cont (j : ℕ) (hb : 1 < b) : Continuous (fun s => totalMode s j b) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_tsum_of_dominated_convergence (f := fun s => part s j b) (g := part x j b)
    (summable_majorant j hb)
  · intro i
    have d : Continuous (fun a : ℤ =>
        (if a = -1 then 2^j * mode j (2*b) i else mode j b i) +
          if a = 1 then mode j b i else 0) := continuous_of_discreteTopology
    exact (d.comp (continuous_apply i)).continuousAt
  · exact Eventually.of_forall fun s i => majorant s j i hb

theorem score_cont (hb : 1 < b) : Continuous (fun s => scoreOf s b) := by
  have m := (mode_cont 0 hb).neg.rexp
  have v := mode_cont 1 hb
  have w := mode_cont 2 hb
  exact ((continuous_const.add (m.pow 2)).mul (v.pow 2)).sub
    ((continuous_const.sub (m.pow 2)).mul w)

theorem pattern_cont : Continuous pattern := by
  apply continuous_pi
  intro i
  have h : Continuous (fun y : Bool => if i = 0 then (0:ℤ) else if y then 1 else -1) :=
    continuous_of_discreteTopology
  exact h.comp (continuous_apply i)

theorem actual (P : Parameter) (j : ℕ) (hb : 1 < b) :
    totalMode (profile P) j b = P.symbol.gas.oddPowers.moment j b := by
  let C := P.symbol
  have a := C.main.local_sum hb j
  have r : HasSum (C.splitSet.indicator (fun p : Nat.Primes => localMoment (p.val:ℝ) j b))
      (C.extra.oddPowers.moment j b) :=
    hasSum_subtype_iff_indicator.mp (C.extra.local_sum hb j)
  rw [QuadraticSymbol.gas,PrimeSystem.join_moment _ _ hb]
  refine ((enumerate.hasSum_iff.mpr (a.add r)).congr_fun ?_).tsum_eq
  intro i
  change part (profile P) j b i =
    localMoment (if C.χ (prime i) = -1 then ((prime i:ℝ)^2) else prime i) j b +
    C.splitSet.indicator (fun p : Nat.Primes => localMoment (p.val:ℝ) j b) (enumerate i)
  have e : enumerate i ∈ C.splitSet ↔ profile P i = 1 := Iff.rfl
  have d : C.χ (prime i) = profile P i := rfl
  rw [part,d,Set.indicator]
  simp only [e, show (enumerate i).val = prime i from rfl,mode]
  by_cases k : profile P i = -1 <;> simp [k,local_square]

theorem actual_sign (P : Parameter) (σ : Statistics) (hb : 1 < b) :
    SignType.sign (deltaC (sectors (dedekind P.K) σ) b) = SignType.sign (scoreOf (profile P) b) := by
  have h := P.symbol.gas.regular hb
  rw [deltaC_congr (fun _ hx => P.dedekind_eq hx) hb,
    sign_indicator h (zero_lt_one.trans hb) (P.symbol.gas.potential_jet hb),scoreOf,biasOf,
    actual P 0 hb, actual P 1 hb, actual P 2 hb, ← P.symbol.gas.potential_eq hb,
    exp_neg_potential h]

theorem actual_cont (P : Parameter) (σ : Statistics) :
    ContinuousOn (deltaC (sectors (dedekind P.K) σ)) (Ioi 1) :=
  (P.symbol.gas.continuous_deltaC σ).congr fun _ h => deltaC_congr (fun _ hx => P.dedekind_eq hx) h σ

end PrimonParity.RealFamily
