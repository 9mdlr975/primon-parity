import PrimonParity.Splitting
import PrimonParity.CharacterSigns
import PrimonParity.Maxima
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Global uniqueness in the Gaussian field and re-entrance in a real quadratic field

The partition in both statements is the real form of Mathlib's
`NumberField.dedekindZeta`, obtained by counting integral ideals.
-/

noncomputable section
open Filter Set Topology NumberField
namespace PrimonParity

abbrev GaussianField := Radicand.gaussian.K
abbrev RealField838 := Radicand.real838.K

theorem Radicand.totallyReal (D : Radicand) (hd : 0 < D.d) : IsTotallyReal D.K := by
  constructor
  intro w
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  let φ := w.embedding
  let r := D.root
  have h : (φ r)^2 = (D.d:ℂ) := by
    rw [← map_pow, Radicand.root_square, RingHom.map_rat_algebraMap, map_intCast]
  have e : ComplexEmbedding.conjugate φ r = φ r := by
    apply Complex.conj_eq_iff_im.mpr
    rw [sq] at h
    have a := congrArg Complex.re h
    have b := congrArg Complex.im h
    norm_num [Complex.mul_re] at a b
    by_contra g
    have d : (φ r).re * (φ r).im = 0 := by linarith
    have l := (mul_eq_zero.mp d).resolve_right g
    have u : (0:ℝ) < D.d := by exact_mod_cast hd
    nlinarith
  apply RingHom.ext
  intro x
  rw [← QuadraticAlgebra.re_smul_add_im_smul x, Algebra.smul_def, Algebra.smul_def,
    map_add, map_mul, map_mul, map_one, map_add, map_mul, map_mul, map_one]
  simp only [RingHom.map_rat_algebraMap]
  rw [show ComplexEmbedding.conjugate w.embedding QuadraticAlgebra.omega =
    w.embedding QuadraticAlgebra.omega from e]

theorem real838_totally_real : IsTotallyReal RealField838 :=
  Radicand.real838.totallyReal (by decide)

theorem real838_degree : Module.finrank ℚ RealField838 = 2 := Radicand.real838.degree

theorem gaussian_dedekind {b : ℝ} (hb : 1 < b) :
    dedekind GaussianField b = gaussianZeta b :=
  Radicand.gaussian.zeta_eq Radicand.gaussian_splitting hb

theorem real838_dedekind {b : ℝ} (hb : 1 < b) :
    dedekind RealField838 b = RealQuadratic.symbol.gas.Z b :=
  Radicand.real838.zeta_eq Radicand.real838_splitting hb

theorem deltaC_congr {Z W : ℝ → ℝ} (h : ∀ x, 1 < x → Z x = W x)
    {b : ℝ} (hb : 1 < b) (a : Statistics) :
    deltaC (sectors Z a) b = deltaC (sectors W a) b := by
  have e : ∀ᶠ x in 𝓝 b, total Z a x = total W a x ∧ orderParam Z x = orderParam W x := by
    filter_upwards [lt_mem_nhds hb] with x hx
    have h₂ := h (2*x) (by linarith)
    cases a <;> simp only [total,fermionZ,orderParam,h x hx,h₂,and_self]
  have p : logZ (sectors Z a).plus =ᶠ[𝓝 b] logZ (sectors W a).plus :=
    e.mono fun _ g => by simp only [logZ,sectors,g.1,g.2]
  have m : logZ (sectors Z a).minus =ᶠ[𝓝 b] logZ (sectors W a).minus :=
    e.mono fun _ g => by simp only [logZ,sectors,g.1,g.2]
  simp only [deltaC,diff,capacity,p.deriv.deriv_eq,m.deriv.deriv_eq]

theorem CriticalTemperature.congr {Z W : ℝ → ℝ} {t : ℝ} (d : CriticalTemperature Z t)
    (h : ∀ x, 1 < x → Z x = W x) : CriticalTemperature W t := by
  refine ⟨d.physical, ?_, ?_, ?_⟩
  · intro a
    apply sub_eq_zero.mp
    change deltaC (sectors W a) t⁻¹ = 0
    rw [← deltaC_congr h (temp_inv d.physical) a]
    exact sub_eq_zero.mpr (d.equal a)
  · intro a T hT
    apply sub_neg.mp
    change deltaC (sectors W a) T⁻¹ < 0
    rw [← deltaC_congr h (temp_inv ⟨hT.1,hT.2.trans d.physical.2⟩) a]
    exact sub_neg.mpr (d.low a T hT)
  · intro a T hT
    apply sub_pos.mp
    change 0 < deltaC (sectors W a) T⁻¹
    rw [← deltaC_congr h (temp_inv ⟨d.physical.1.trans hT.1,hT.2⟩) a]
    exact sub_pos.mpr (d.high a T hT)

/-- Global uniqueness for the actual ideal partition of ℚ(i). -/
theorem gaussian_field_reversal :
    ∃! t, CriticalTemperature (dedekind GaussianField) t ∧
      t ∈ Ioo (683463350316606903043864616465966470767994 / 10^42) (683463350316606903043864616465966470767995 / 10^42) ∧
      t⁻¹ ∈ Ioo (14631362450331257187804335426931752811116307 / 10^43) (14631362450331257187804335426931752811116308 / 10^43) := by
  obtain ⟨t,⟨d,g⟩,u⟩ := gaussian_reversal
  exact ⟨t, ⟨d.congr (fun _ h => (gaussian_dedekind h).symm), g⟩,
    fun T h => u T ⟨h.1.congr (fun _ e => gaussian_dedekind e), h.2⟩⟩

/-- The four witnessed signs in ℚ(√838). -/
theorem real838_signs (a : Statistics) :
    0 < deltaC (sectors (dedekind RealField838) a) (9/8) ∧
    deltaC (sectors (dedekind RealField838) a) (7/4) < 0 ∧
    0 < deltaC (sectors (dedekind RealField838) a) (19/8) ∧
    deltaC (sectors (dedekind RealField838) a) 4 < 0 := by
  have e := fun {b : ℝ} (hb : 1 < b) => deltaC_congr (fun _ h => real838_dedekind h) hb a
  rw [e (by norm_num : (1:ℝ)<9/8), e (by norm_num : (1:ℝ)<7/4),
    e (by norm_num : (1:ℝ)<19/8), e (by norm_num : (1:ℝ)<4)]
  exact ⟨RealQuadratic.first_sign a, RealQuadratic.second_sign a,
    RealQuadratic.third_sign a, RealQuadratic.fourth_sign a⟩

/-- A totally real quadratic field has at least three distinct parity reversals. -/
theorem real_field_multi_reversal (a : Statistics) :
    ThreeReversals (deltaC (sectors (dedekind RealField838) a)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := real838_signs a
  refine three_of_signs (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ h₁ h₂ h₃ h₄
  have h : Icc (9/8:ℝ) 4 ⊆ Ioi 1 := fun _ hx => lt_of_lt_of_le (by norm_num) hx.1
  refine ((RealQuadratic.symbol.gas.continuous_deltaC a).mono h).congr ?_
  intro b hb
  exact deltaC_congr (fun _ e => real838_dedekind e) (h hb) a

end PrimonParity
