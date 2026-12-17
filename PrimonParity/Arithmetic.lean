import PrimonParity.Rational
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
# The canonical state sums over the positive integers

The bosonic signed trace uses Liouville's function. For fermions the
unsigned trace uses μ² and the signed trace uses μ. Thus the fermionic
state space consists of squarefree integers. All four projections below
are absolutely convergent on β > 1.
-/

noncomputable section
open Real
namespace PrimonParity

theorem PrimeSystem.mean_product {ι : Type*} {c b : ℝ} (P : PrimeSystem ι c) (h : c < b) :
    HasProd (fun i => (1-P.norm i^(-b)) / (1+P.norm i^(-b))) (orderParam P.Z b) := by
  have z := P.positive h
  have d := P.positive (P.double_gt h)
  have f : 0 < fermionZ P.Z b := div_pos z d
  have k := ((P.boson_product h).inv₀ z.ne').mul ((P.fermion_product h).inv₀ f.ne')
  rw [fermionZ,show (P.Z b)⁻¹ * (P.Z b/P.Z (2*b))⁻¹ = orderParam P.Z b by
    unfold orderParam; field_simp] at k
  exact k.congr_fun fun _ => by rw [inv_inv,div_eq_mul_inv]; rfl

open ArithmeticFunction

def bosonTrace (b : ℝ) (n : ℕ) := (liouville n : ℝ) * (n:ℝ)^(-b)

def fermionTrace (j : ℕ) (b : ℝ) (n : ℕ) := (moebius n : ℝ)^j * (n:ℝ)^(-b)

private def bosonHom (b : ℝ) : ℕ →*₀ ℝ where
  toFun := bosonTrace b
  map_zero' := by simp [bosonTrace]
  map_one' := by simp [bosonTrace,liouville_apply_one]
  map_mul' m n := by
    rw [bosonTrace,bosonTrace,bosonTrace,liouville_apply_mul,Int.cast_mul,Nat.cast_mul,
      mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring

variable {b : ℝ}

theorem unsigned_boson_sum (h : 1 < b) : HasSum (fun n : ℕ => (n:ℝ)^(-b)) (zeta b) := by
  rw [(Real.summable_nat_rpow.mpr (neg_lt_neg h)).hasSum_iff, zeta_series h]
  simp only [rpow_neg (Nat.cast_nonneg _),one_div]

theorem liouville_sum (h : 1 < b) : HasSum (bosonTrace b) (zeta (2*b)/zeta b) := by
  have s : Summable (bosonTrace b) := by
    refine .of_norm_bounded (unsigned_boson_sum h).summable fun n => ?_
    have t := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-b)
    by_cases hn : n = 0
    · simp [bosonTrace,hn,Real.zero_rpow (by linarith : -b ≠ 0)]
    · simp [bosonTrace,liouville_apply hn,Real.norm_of_nonneg t]
  have e := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := bosonHom b) s.norm
  have d := (rationalPrimes.fermion_product h).inv₀
    (show fermionZ rationalPrimes.Z b ≠ 0 from
      (div_pos (zeta_regular h).pos (zeta_regular h).pos₂).ne')
  rw [fermionZ, inv_div] at d
  rw [s.hasSum_iff]
  refine e.unique (d.congr_fun ?_)
  intro p
  change (1-(liouville p.val : ℝ)*(p.val:ℝ)^(-b))⁻¹ = (1+(p.val:ℝ)^(-b))⁻¹
  simp [liouville_apply p.property.ne_zero,cardFactors_apply_prime p.property]

private theorem fermion_prod (j : ℕ) (hj : j ≠ 0) (h : 1 < b) :
    HasSum (fermionTrace j b) (∏' p : Nat.Primes, (1 + (-1:ℝ)^j * rationalPrimes.q b p)) := by
  have s : Summable (fermionTrace j b) := by
    refine .of_norm_bounded (unsigned_boson_sum h).summable fun n => ?_
    have t := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (-b)
    rcases moebius_eq_or n with e|e|e <;>
      simp [fermionTrace, e, zero_pow hj, Real.norm_of_nonneg t, t]
  have e : fermionTrace j b 1 = 1 := by simp [fermionTrace]
  have m {a c : ℕ} (h : a.Coprime c) :
      fermionTrace j b (a*c) = fermionTrace j b a * fermionTrace j b c := by
    rw [fermionTrace,fermionTrace,fermionTrace,isMultiplicative_moebius.2 h, Int.cast_mul, mul_pow,
      Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  have l := EulerProduct.eulerProduct_hasProd e m s.norm
    (by simp [fermionTrace,zero_pow hj])
  rw [s.hasSum_iff]
  symm
  apply HasProd.tprod_eq
  refine l.congr_fun ?_
  intro p
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ,Finset.sum_range_one, pow_zero, e, pow_one, fermionTrace,
      moebius_apply_prime p.property]
    simp [PrimeSystem.q,rationalPrimes]
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [fermionTrace,moebius_apply_prime_pow p.property (by omega),ite_eq_right (by omega),
      Int.cast_zero,zero_pow hj,zero_mul]

theorem moebius_sum (h : 1 < b) : HasSum (fermionTrace 1 b) (1 / zeta b) := by
  have a := fermion_prod 1 one_ne_zero h
  have d := ((rationalPrimes.boson_product h).inv₀ (rationalPrimes.positive h).ne').tprod_eq
  simp only [inv_inv] at d
  simpa only [pow_one,neg_one_mul,← sub_eq_add_neg,d,one_div,zeta] using a

theorem squarefree_sum (h : 1 < b) : HasSum (fermionTrace 2 b) (fermionZ zeta b) := by
  simpa only [neg_sq,one_pow,one_mul,(rationalPrimes.fermion_product h).tprod_eq,zeta] using
    fermion_prod 2 (by decide) h

/-- The microstates that contribute in each statistics. -/
def allowed : Statistics → ℕ → Prop
  | .boson => fun n => n ≠ 0
  | .fermion => fun n => Squarefree n

open scoped Classical in
def state (a : Statistics) (sign : ℤ) (b : ℝ) (n : ℕ) :=
  if allowed a n ∧ liouville n = sign then (n:ℝ)^(-b) else 0

private theorem state_eq (a : Statistics) (n : ℕ) (b : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hb : 1 < b) :
    state a s b n =
    match a with
    | .boson => ((n:ℝ)^(-b) + s * bosonTrace b n) / 2
    | .fermion => (fermionTrace 2 b n + s * fermionTrace 1 b n) / 2 := by
  by_cases hn : n = 0
  · subst n
    cases a <;> simp [state,allowed,bosonTrace,fermionTrace,Real.zero_rpow (by linarith : -b ≠ 0)]
  have h : liouville n = 1 ∨ liouville n = -1 := by
    rw [liouville_apply hn]
    rcases Nat.even_or_odd (cardFactors n) with g|g
    · exact Or.inl g.neg_one_pow
    · exact Or.inr g.neg_one_pow
  cases a with
  | boson =>
    rcases hs with rfl|rfl <;> rcases h with e|e <;> norm_num [state,allowed,hn,bosonTrace,e]
  | fermion =>
    by_cases hq : Squarefree n
    · have u : moebius n = liouville n := by rw [moebius_apply_of_squarefree hq, liouville_apply hn]
      rcases hs with rfl|rfl <;> rcases h with e|e <;>
        norm_num [state,allowed,hq,fermionTrace,u,e]
    · simp [state,allowed,hq,fermionTrace,moebius_eq_zero_of_not_squarefree hq]

/-- The plus sector sums the even states and the minus sector the odd ones. -/
theorem arithmetic_sectors (h : 1 < b) (a : Statistics) :
    HasSum (state a 1 b) ((sectors zeta a).plus b) ∧
    HasSum (state a (-1) b) ((sectors zeta a).minus b) := by
  have d := zeta_regular h
  have t := unsigned_boson_sum h
  have s := liouville_sum h
  have u := squarefree_sum h
  have v := moebius_sum h
  cases a with
  | boson =>
    rw [(boson_formula d.pos.ne').1,(boson_formula d.pos.ne').2]
    exact ⟨((t.add s).div_const 2).congr_fun fun n => by
      simp [state_eq .boson n b 1 (by simp) h],
      ((t.sub s).div_const 2).congr_fun fun n => by
      simp [state_eq .boson n b (-1) (by simp) h,sub_eq_add_neg]⟩
  | fermion =>
    rw [(fermion_formula d.pos.ne' d.pos₂.ne').1,(fermion_formula d.pos.ne' d.pos₂.ne').2]
    exact ⟨((u.add v).div_const 2).congr_fun fun n => by
      simp [state_eq .fermion n b 1 (by simp) h],
      ((u.sub v).div_const 2).congr_fun fun n => by
      simp [state_eq .fermion n b (-1) (by simp) h,sub_eq_add_neg]⟩

end PrimonParity
