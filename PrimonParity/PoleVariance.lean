import PrimonParity.LogIntervals
import PrimonParity.PrefixDichotomy

/-!
# Uniform centred energy estimate near the pole

On 0 < δ ≤ 1/4 the full odd-power measure has centred moment at 1/δ
at most 2/δ³. Positivity allows passage to all powers, where a single
interval check suffices for the regular eta factor.
-/

noncomputable section
open Real
namespace PrimonParity.Prefix

private theorem eta_combo {s : ℝ} (h : 1 < s) (hu : s ≤ 1.25) :
    0 < (Model.data .eta s).logarithm.combo (s-1) := by
  let b : Fixed.Box := ⟨Fixed.S, Fixed.S*5/4⟩
  have hb : Fixed.Holds b s := by
    have a := h.le
    have d := Fixed.den_real
    have e : (↑(Fixed.S*5/4) : ℝ) = (Fixed.den:ℝ)*1.25 := by norm_num [Fixed.S,Fixed.den]
    simp only [Fixed.Holds,b,e]
    rw [Fixed.S,Int.cast_natCast]
    exact ⟨le_mul_of_one_le_right d.le a,mul_le_mul_of_nonneg_left hu d.le⟩
  have v := Fixed.data_ok hb h.le (by decide +kernel)
    (by decide : 0 < 25) (by decide) .eta
  exact ((v.logBox (by decide +kernel)).combo (hb.sub Fixed.Holds.one)).pos (by decide +kernel)

private theorem correction_algebra {a t : ℝ} (ha : 0 < a) (hu : a ≤ 1/4)
    (ht : 0 ≤ t) (h : t*(1+a/2) ≤ 1) :
    t*(1 + (a+t)*(a+2*t-2)) ≤ 1 := by
  have le : t ≤ 1 := by nlinarith
  have m : a+2*t-2 ≤ a^2/2 := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < 1+a/2)
    linarith only [h,show 0 ≤ a^3 by positivity]
  have l : (a+t)*(a+2*t-2) ≤ a/2 := by
    refine (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ a+t)).trans ?_
    have e : (a+t)*a ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right e ha.le]
  exact (mul_le_mul_of_nonneg_left (add_le_add_right l 1) ht).trans h

private theorem correction_estimate {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/4) :
    let t := a/(exp a - 1)
    t*(1+(a+t)*(a+2*t-2)) ≤ 1 := by
  have p := sub_pos.mpr (one_lt_exp_iff.mpr ha)
  apply correction_algebra ha hu (div_nonneg ha.le p.le)
  have g := sum_le_exp_of_nonneg ha.le 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at g
  rw [div_mul_eq_mul_div,div_le_one p]
  linarith

private theorem correction_jet {s : ℝ} (hs : 1 < s) :
    let L := log 2
    let p := L / (exp ((s-1)*L) - 1)
    (Model.D s).logarithm.d = p ∧
    (Model.D s).logarithm.e = -(L*p) - p^2 ∧
    (Model.D s).logarithm.f = L^2*p + 3*L*p^2 + 2*p^3 := by
  let t := exp ((s-1)*log 2)
  have ht : 0 < t-1 := sub_pos.mpr (one_lt_exp_iff.mpr
    (mul_pos (sub_pos.mpr hs) (log_pos (by norm_num))))
  have hp : 0 < t := exp_pos _
  have h : exp (-s*log 2) = 1 / (2*t) := by
    unfold t
    rw [show -s*log 2 = -(log 2 + (s-1)*log 2) by ring, exp_neg, exp_add,
      exp_log (by norm_num : (0:ℝ)<2), one_div]
  have g : (Model.D s).v = 1 - 1/t ∧ (Model.D s).d = log 2 / t ∧
      (Model.D s).e = -(log 2 ^ 2 / t) ∧ (Model.D s).f = log 2 ^ 3 / t := by
    simp only [Model.D,Model.data,Family.value,Euler.atom,Jet.sub,Jet.twice,Jet.double,h]
    constructor
    · field_simp
      ring
    constructor
    · field_simp
      ring
    constructor <;> field_simp <;> ring
  have h₀ : 0 < 1-1/t := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  simp only [Jet.logarithm,g.1,g.2.1,g.2.2.1,g.2.2.2]
  rw [show exp ((s-1)*log 2) = t from rfl]
  constructor
  · field_simp
  constructor <;> field_simp
  ring

private theorem correction_combo {s : ℝ} (hs : 1 < s) (hu : s ≤ 1.25) :
    (s-1) * (Model.D s).logarithm.combo (s-1) ≤ 1 := by
  have g := correction_jet hs
  dsimp only at g
  have h₀ : 0 < (s-1)*log 2 := mul_pos (sub_pos.mpr hs) (log_pos (by norm_num))
  have h₁ : (s-1)*log 2 ≤ 1/4 := by nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Jet.combo,g.1,g.2.1,g.2.2]
  refine le_trans (le_of_eq ?_) (correction_estimate h₀ h₁)
  ring

theorem centered_near {s : ℝ} (hs : 1 < s) (hu : s ≤ 1.25) :
    (s-1)^3 * rationalPrimes.oddPowers.centered s (s-1)⁻¹ ≤ 2 := by
  have d := sub_pos.mpr hs
  have e : (s-1)^3 * rationalPrimes.allPowers.centered s (s-1)⁻¹ =
      (s-1) * ((Model.D s).logarithm.combo (s-1) -
        (Model.data .eta s).logarithm.combo (s-1)) := by
    rw [Spectrum.center_eq, all_jet hs, Jet.centered, Jet.sub, Jet.combo, Jet.combo]
    dsimp only
    field_simp
    ring
  have w := mul_le_mul_of_nonneg_left (rationalPrimes.odd_center_le hs (s-1)⁻¹)
    (pow_nonneg d.le 3)
  rw [mul_left_comm, e] at w
  linarith only [w,correction_combo hs hu,mul_pos d (eta_combo hs hu)]

theorem Start.transverse_near (g : Start) {k : ℕ} (hk : 15 ≤ k)
    {s : ℝ} (hs : 1 < s) (hu : s ≤ 1.25) : transverse k s := by
  have d := sub_pos.mpr hs
  have h := zero_lt_one.trans hs
  rcases le_total (S k) (2 * V k s) with a|a
  · exact narrow (by omega) hs.le
      (g.quarter.trans ((V_anti _ h hu).trans (V_mono h hk))) a
  apply via_center (by omega) h (s-1)⁻¹
  apply lt_of_mul_lt_mul_left _ (pow_pos d 3).le
  have l := (mul_le_mul_of_nonneg_left (X_le k hs (s-1)⁻¹) (pow_pos d 3).le).trans
    (centered_near hs hu)
  rw [← mul_pow]
  exact (l.trans_lt (by norm_num : (2:ℝ) < 1.26^3)).trans
    (pow_lt_pow_left₀ (g.fast hk hs hu a) (by norm_num) (by decide))

end PrimonParity.Prefix
