import PrimonParity.GridQ
import PrimonParity.GridGaussian
import PrimonParity.ColdTail
import PrimonParity.TwoPrimes

/-!
# Global uniqueness for the rational and Gaussian prime spectra

The certified score is positive up to 5/4 and strictly decreasing on
[5/4, 15/8]. It is negative from 15/8 through 4. The remaining half-line
is covered by the two-level determinant bound, with no monotonicity
assumption on the heat-capacity difference.
-/

noncomputable section
open Set Filter Topology
namespace PrimonParity
namespace Model

def lower : Model → ℝ
  | .rational => 16689876492133457708276253116187275583706702 / 10^43
  | .gaussian => 14631362450331257187804335426931752811116307 / 10^43

def upper : Model → ℝ
  | .rational => 16689876492133457708276253116187275583706703 / 10^43
  | .gaussian => 14631362450331257187804335426931752811116308 / 10^43

def tempLower : Model → ℝ
  | .rational => 599165608248411041090238632391632379599054 / 10^42
  | .gaussian => 683463350316606903043864616465966470767994 / 10^42

def tempUpper : Model → ℝ
  | .rational => 599165608248411041090238632391632379599055 / 10^42
  | .gaussian => 683463350316606903043864616465966470767995 / 10^42

variable (M : Model) {x : ℝ}

theorem bracket : 5/4 < M.lower ∧ M.lower < M.upper ∧ M.upper < 15/8 := by
  cases M <;> norm_num [lower,upper]

theorem inverse_bracket (h : x ∈ Ioo M.lower M.upper) :
    x⁻¹ ∈ Ioo M.tempLower M.tempUpper := by
  have l := M.bracket
  have e : 0 < M.lower := by linarith [l.1]
  have p : M.tempLower ≤ M.upper⁻¹ ∧ M.lower⁻¹ ≤ M.tempUpper := by
    cases M <;> norm_num [tempLower,tempUpper,lower,upper]
  exact ⟨p.1.trans_lt ((inv_lt_inv₀ (e.trans l.2.1) (e.trans h.1)).mpr h.2),
    ((inv_lt_inv₀ (e.trans h.1) e).mpr h.1).trans_le p.2⟩

theorem endpoint_signs : 0 < M.score M.lower ∧ M.score M.upper < 0 := by
  cases M with
  | rational =>
    simpa only [Fixed.Claim.trueAt, Fixed.decimal, Nat.cast_ofNat, lower, upper] using
      And.intro Fixed.Q.endpoint1 Fixed.Q.endpoint2
  | gaussian =>
    simpa only [Fixed.Claim.trueAt, Fixed.decimal, Nat.cast_ofNat, lower, upper] using
      And.intro Fixed.Gaussian.endpoint1 Fixed.Gaussian.endpoint2

theorem hot_score (h : 1 ≤ x) (hx : x ≤ 5/4) : 0 < M.score x := by
  have H : Fixed.On .positive M 64 80 := by
    cases M
    · exact Fixed.Q.positive
    · exact Fixed.Gaussian.positive
  exact H h (by norm_num; exact h) (by norm_num; linarith)

theorem middle_slope (h : 5/4 ≤ x) (hx : x ≤ 15/8) : M.gradient x < 0 := by
  have H : Fixed.On .decreasing M 80 120 := by
    cases M
    · exact Fixed.Q.decreasing
    · exact Fixed.Gaussian.decreasing
  exact H (by linarith : 1 ≤ x) (by norm_num; linarith) (by norm_num; linarith)

theorem cold_score (h : 15/8 ≤ x) : M.score x < 0 := by
  by_cases hx : x ≤ 4
  · have H : Fixed.On .negative M 120 256 := by
      cases M
      · exact Fixed.Q.negative
      · exact Fixed.Gaussian.negative
    exact H (by linarith : 1 ≤ x) (by norm_num; linarith) (by norm_num; exact hx)
  · rw [← sign_eq_neg_one_iff, ← M.sign (by linarith : 1 < x) .boson, sign_eq_neg_one_iff]
    cases M
    · exact rational_cold (by linarith) _
    · exact gaussian_cold (by linarith) _

theorem middle_anti : StrictAntiOn M.score (Icc (5/4) (15/8)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · intro x hx
    exact (M.score_deriv (by linarith [hx.1] : 1 < x)).continuousAt.continuousWithinAt
  · intro x hx
    have h := interior_subset hx
    rw [(M.score_deriv (by linarith [h.1] : 1 < x)).deriv]
    exact M.middle_slope h.1 h.2

theorem reversal : ∃ b ∈ Ioo M.lower M.upper, ∀ a, ReversalAt (deltaC (sectors M.Z a)) 1 b := by
  obtain ⟨l,m,u⟩ := M.bracket
  have d : ContinuousOn M.score (Icc M.lower M.upper) :=
    fun x hx => (M.score_deriv (by linarith [hx.1] : 1 < x)).continuousAt.continuousWithinAt
  obtain ⟨b,hb,e⟩ := intermediate_value_Ioo' m.le d
    ⟨M.endpoint_signs.2,M.endpoint_signs.1⟩
  have h : b ∈ Icc (5/4 : ℝ) (15/8) := ⟨(l.trans hb.1).le,(hb.2.trans u).le⟩
  have b₀ : 1 < b := by linarith [h.1]
  refine ⟨b,hb,fun a => ⟨b₀, ?_, ?_, ?_⟩⟩
  · rw [← sign_eq_zero_iff, M.sign b₀, e, sign_zero]
  · intro x hx hxb
    rw [← sign_eq_one_iff, M.sign hx, sign_eq_one_iff]
    rcases le_total x (5/4) with g|g
    · exact M.hot_score hx.le g
    · exact lt_of_eq_of_lt e.symm (M.middle_anti ⟨g,hxb.le.trans h.2⟩ h hxb)
  · intro x hbx
    rw [← sign_eq_neg_one_iff, M.sign (b₀.trans hbx), sign_eq_neg_one_iff]
    rcases le_total (15/8) x with g|g
    · exact M.cold_score g
    · exact (M.middle_anti h ⟨h.1.trans hbx.le,g⟩ hbx).trans_eq e

end Model

/-- The crossing is a condition on the actual sector capacities as functions of temperature. -/
structure CriticalTemperature (Z : ℝ → ℝ) (t : ℝ) : Prop where
  physical : t ∈ Ioo (0:ℝ) 1
  equal : ∀ a, atTemp (capacity (sectors Z a).plus) t = atTemp (capacity (sectors Z a).minus) t
  low : ∀ a, ∀ T ∈ Ioo 0 t, atTemp (capacity (sectors Z a).plus) T <
    atTemp (capacity (sectors Z a).minus) T
  high : ∀ a, ∀ T ∈ Ioo t 1, atTemp (capacity (sectors Z a).minus) T <
    atTemp (capacity (sectors Z a).plus) T

namespace CriticalTemperature

variable {Z : ℝ → ℝ} {b t T : ℝ}

theorem of_reversal (h : ∀ a, ReversalAt (deltaC (sectors Z a)) 1 b) :
    CriticalTemperature Z b⁻¹ := by
  have h₁ := (h .boson).above
  have h₀ := zero_lt_one.trans h₁
  refine ⟨⟨inv_pos.mpr h₀, inv_lt_one_of_one_lt₀ h₁⟩, ?_, ?_, ?_⟩
  · intro a
    simp only [atTemp, inv_inv]
    exact sub_eq_zero.mp (h a).zero
  · intro a T hT
    have e := (inv_lt_inv₀ (inv_pos.mpr h₀) hT.1).mpr hT.2
    rw [inv_inv] at e
    exact sub_neg.mp ((h a).cold e)
  · intro a T hT
    have p := (inv_pos.mpr h₀).trans hT.1
    have e := (inv_lt_inv₀ p (inv_pos.mpr h₀)).mpr hT.1
    rw [inv_inv] at e
    exact sub_pos.mp ((h a).hot (temp_inv ⟨p,hT.2⟩) e)

theorem unique (h : CriticalTemperature Z t) (a : Statistics) (hT : T ∈ Ioo (0:ℝ) 1) :
    atTemp (deltaC (sectors Z a)) T = 0 ↔ T = t := by
  change atTemp (capacity (sectors Z a).plus) T - atTemp (capacity (sectors Z a).minus) T = 0 ↔ _
  rw [sub_eq_zero]
  rcases lt_trichotomy T t with l|e|r
  · exact iff_of_false (h.low a T ⟨hT.1,l⟩).ne l.ne
  · exact iff_of_true (e ▸ h.equal a) e
  · exact iff_of_false (h.high a T ⟨r,hT.2⟩).ne' r.ne'

end CriticalTemperature

theorem Model.critical (M : Model) :
    ∃! t, CriticalTemperature M.Z t ∧ t ∈ Ioo M.tempLower M.tempUpper ∧
      t⁻¹ ∈ Ioo M.lower M.upper := by
  obtain ⟨b,hb,H⟩ := M.reversal
  have h := CriticalTemperature.of_reversal H
  refine ⟨b⁻¹, ⟨h, M.inverse_bracket hb, by rwa [inv_inv]⟩, ?_⟩
  intro t ht
  exact (h.unique .boson ht.1.physical).mp (sub_eq_zero.mpr (ht.1.equal .boson))

theorem rational_reversal :
    ∃! t, CriticalTemperature zeta t ∧
      t ∈ Ioo (599165608248411041090238632391632379599054 / 10^42) (599165608248411041090238632391632379599055 / 10^42) ∧
      t⁻¹ ∈ Ioo (16689876492133457708276253116187275583706702 / 10^43) (16689876492133457708276253116187275583706703 / 10^43) :=
  Model.rational.critical

theorem gaussian_reversal :
    ∃! t, CriticalTemperature gaussianZeta t ∧
      t ∈ Ioo (683463350316606903043864616465966470767994 / 10^42) (683463350316606903043864616465966470767995 / 10^42) ∧
      t⁻¹ ∈ Ioo (14631362450331257187804335426931752811116307 / 10^43) (14631362450331257187804335426931752811116308 / 10^43) :=
  Model.gaussian.critical

end PrimonParity
