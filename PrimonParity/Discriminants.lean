import PrimonParity.UnboundedFields

/-!
# Discriminants of the quadratic examples

The trace pairing in the integral basis 1, θ is diagonal. Thus the
discriminant is 4d, distinguishing the real fields in the construction.
-/

noncomputable section
open NumberField
namespace PrimonParity
namespace Radicand

variable (D : Radicand)

private def coordinates : (Fin 2 → ℤ) →ₗ[ℤ] 𝓞 D.K where
  toFun x := x 0 + x 1 * D.theta
  map_add' x y := by simp; ring
  map_smul' z x := by simp [zsmul_eq_mul]; ring

private theorem coordinates_bijective : Function.Bijective D.coordinates := by
  constructor
  · intro x y h
    have e := congrArg (algebraMap (𝓞 D.K) D.K) h
    change algebraMap (𝓞 D.K) D.K (↑(x 0) + ↑(x 1) * D.theta) =
      algebraMap (𝓞 D.K) D.K (↑(y 0) + ↑(y 1) * D.theta) at e
    simp only [map_add,map_mul,map_intCast,show algebraMap (𝓞 D.K) D.K D.theta = D.root from rfl] at e
    have a := congrArg QuadraticAlgebra.re e
    have b := congrArg QuadraticAlgebra.im e
    simp [root] at a b
    funext i
    fin_cases i
    · exact a
    · exact b
  · intro x
    obtain ⟨a,b,he⟩ := D.integral_basis x
    exact ⟨![a,b],he.symm⟩

def pairBasis : Module.Basis (Fin 2) ℤ (𝓞 D.K) :=
  (Pi.basisFun ℤ (Fin 2)).map (LinearEquiv.ofBijective D.coordinates D.coordinates_bijective)

theorem pairBasis_zero : D.pairBasis 0 = 1 := by
  rw [pairBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  change D.coordinates (Pi.single 0 1) = _
  simp [coordinates]

theorem pairBasis_one : D.pairBasis 1 = D.theta := by
  rw [pairBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  change D.coordinates (Pi.single 1 1) = _
  simp [coordinates]

theorem theta_mul : D.theta * D.theta = D.d := by
  apply NumberField.RingOfIntegers.coe_injective
  rw [map_mul,map_intCast]
  change D.root * D.root = _
  rw [← sq,D.root_square,map_intCast]

theorem trace_theta : Algebra.trace ℤ (𝓞 D.K) D.theta = 0 := by
  rw [Algebra.trace_eq_matrix_trace D.pairBasis, Matrix.trace_fin_two,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    pairBasis_zero,pairBasis_one,mul_one,theta_mul]
  have r : D.pairBasis.repr D.theta = Finsupp.single 1 1 :=
    D.pairBasis_one ▸ D.pairBasis.repr_self 1
  have q : (D.d : 𝓞 D.K) = D.d • D.pairBasis 0 := by simp [pairBasis_zero,zsmul_eq_mul]
  rw [r,q,map_smul,Module.Basis.repr_self]
  simp

theorem discriminant : NumberField.discr D.K = 4*D.d := by
  have t (n : ℤ) : Algebra.trace ℤ (𝓞 D.K) n = 2*n := by
    have d := Algebra.trace_algebraMap_of_basis D.pairBasis n
    simpa using d
  have t₁ : Algebra.trace ℤ (𝓞 D.K) 1 = 2 := by simpa using t 1
  rw [← NumberField.discr_eq_discr D.K D.pairBasis, Algebra.discr_def, Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,pairBasis_zero,
    pairBasis_one,theta_mul,mul_one,one_mul,trace_theta,t₁,t]
  ring

end Radicand

theorem gaussian_discriminant : NumberField.discr GaussianField = -4 := by
  rw [Radicand.gaussian.discriminant]
  rfl

theorem real838_discriminant : NumberField.discr RealField838 = 3352 := by
  rw [Radicand.real838.discriminant]
  rfl

theorem RealFamily.Parameter.discriminant (P : RealFamily.Parameter) :
    NumberField.discr P.K = 8*(P.p:ℤ) := by
  rw [P.rad.discriminant]
  change 4 * (2 * (P.p:ℤ)) = _
  ring

theorem RealFamily.Parameter.distinct {P Q : RealFamily.Parameter} (h : P.p ≠ Q.p) :
    ¬ Nonempty (P.K ≃+* Q.K) := by
  rintro ⟨e⟩
  have g := NumberField.discr_eq_discr_of_ringEquiv _ e
  rw [P.discriminant,Q.discriminant] at g
  omega

end PrimonParity
