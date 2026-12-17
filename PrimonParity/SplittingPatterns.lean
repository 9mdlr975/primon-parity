import PrimonParity.FieldReversals
import PrimonParity.Unbounded
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Arbitrary finite splitting patterns in real quadratic fields

We use the family ℚ(√(2p)) with p prime, p ≡ 3 modulo 4. At each odd
prime q, select a nonzero residue for 2p with the desired quadratic
character. The Chinese remainder theorem and Dirichlet's theorem give
arbitrarily large parameters realizing all the choices simultaneously.
-/

noncomputable section
namespace PrimonParity.RealFamily
open Prefix Selection NumberField

structure Parameter where
  p : ℕ
  isPrime : p.Prime
  residue : p % 4 = 3

namespace Parameter
variable (P : Parameter)

instance prime : Fact P.p.Prime := ⟨P.isPrime⟩

theorem odd : P.p % 2 = 1 := by have := P.residue; omega

theorem not_two : P.p ≠ 2 := by have := P.residue; omega

def rad : Radicand where
  d := 2 * (P.p:ℤ)
  free := by
    have e := (Nat.coprime_primes Nat.prime_two P.isPrime).mpr P.not_two.symm
    have u := (Nat.squarefree_mul e).mpr
      ⟨(Nat.prime_iff.mp Nat.prime_two).squarefree,(Nat.prime_iff.mp P.isPrime).squarefree⟩
    exact_mod_cast Int.squarefree_natCast.mpr u
  residue := by
    have h : (P.p:ℤ)%4 = 3 := by exact_mod_cast P.residue
    omega

abbrev K := P.rad.K

def symbol : QuadraticSymbol where
  χ n := ZMod.χ₈' n * legendreSym P.p n
  one := by simp
  mul m n := by
    rw [Nat.cast_mul,Nat.cast_mul,map_mul,legendreSym.mul]
    ring
  values n := by
    have a : ZMod.χ₈' n = 0 ∨ ZMod.χ₈' n = 1 ∨ ZMod.χ₈' n = -1 := by
      rw [ZMod.χ₈'_nat_eq_if_mod_eight]
      split_ifs <;> simp
    have b : legendreSym P.p n = 0 ∨ legendreSym P.p n = 1 ∨ legendreSym P.p n = -1 := by
      by_cases h : ((n:ℤ):ZMod P.p) = 0
      · exact Or.inl ((legendreSym.eq_zero_iff P.p n).mpr h)
      · exact Or.inr (legendreSym.eq_one_or_neg_one P.p h)
    rcases a with e|e|e <;> rcases b with f|f|f <;> rw [e,f] <;> norm_num

theorem splits : P.rad.SplitsBy P.symbol where
  at_two := by
    change ZMod.χ₈' (↑(2:ℕ)) * _ = 0
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, ite_eq_left (by decide),zero_mul]
  odd := by
    intro q hq hn
    have ho := hq.out.eq_two_or_odd.resolve_left hn
    have e : ZMod.χ₈' q = ZMod.χ₄ q * ZMod.χ₈ q := by
      simpa only [Int.cast_natCast] using ZMod.χ₈'_int_eq_χ₄_mul_χ₈ q
    have qr := legendreSym.quadratic_reciprocity' P.not_two hn
    rw [pow_mul, ZMod.neg_one_pow_div_two_of_three_mod_four P.residue,
      ← ZMod.χ₄_eq_neg_one_pow ho] at qr
    change ZMod.χ₈' q * legendreSym P.p q = legendreSym q (2*(P.p:ℤ))
    rw [e,legendreSym.mul,legendreSym.at_two hn,qr]
    ring

theorem dedekind_eq {b : ℝ} (hb : 1 < b) : dedekind P.K b = P.symbol.gas.Z b :=
  P.rad.zeta_eq P.splits hb

end Parameter

/-- The requested unramified behaviour, with 2 always ramified. -/
def pattern (s : Mask) (i : ℕ) : ℤ := if i = 0 then 0 else if s i then 1 else -1

def profile (P : Parameter) (i : ℕ) : ℤ := P.symbol.χ (prime i)

private theorem odd_prime {i : ℕ} (h : 0 < i) : prime i ≠ 2 := by
  have e := ordered h
  simpa [prime] using e.ne'

private theorem local_choice (s : Mask) (i : ℕ) (h : 0 < i) :
    ∃ r : ℕ, r.Coprime (prime i) ∧
      ∀ P : Parameter, P.p ≡ r [MOD prime i] → profile P i = pattern s i := by
  let q := prime i
  let _ : Fact q.Prime := ⟨prime_spec _⟩
  have hn : q ≠ 2 := odd_prime h
  have hn₂ : (2:ZMod q) ≠ 0 := by
    have e : ¬ q ∣ 2 := fun d => hn ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp d)
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 q).not.mpr e
  obtain ⟨x,hx,hg⟩ : ∃ x : ZMod q, x ≠ 0 ∧ quadraticChar (ZMod q) x = pattern s i := by
    rw [pattern, ite_eq_right h.ne']
    split
    · exact ⟨1,one_ne_zero,map_one _⟩
    · obtain ⟨x,hx⟩ := quadraticChar_exists_neg_one (F := ZMod q)
        (by rw [ZMod.ringChar_zmod_n]; exact hn)
      exact ⟨x,fun e => by rw [e, MulChar.map_zero] at hx; norm_num at hx,hx⟩
  let y := x / 2
  have ey : (y.val : ZMod q) = y := ZMod.natCast_zmod_val _
  refine ⟨y.val, Nat.Coprime.symm ((prime_spec i).coprime_iff_not_dvd.mpr ?_),?_⟩
  · intro e
    have z : (y.val : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr e
    exact div_ne_zero hx hn₂ (ey.symm.trans z)
  · intro P e
    have d : (P.p : ZMod q) = y := ((ZMod.natCast_eq_natCast_iff _ _ q).mpr e).trans ey
    change P.symbol.χ q = _
    rw [P.splits.odd q hn]
    change quadraticChar (ZMod q) ((↑(2 * (P.p:ℤ))) : ZMod q) = _
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, d, show (2:ZMod q)*y = x by
      unfold y; field_simp, hg]

theorem prescribe (s : Mask) (k N : ℕ) :
    ∃ P : Parameter, N < P.p ∧ ∀ i < k, profile P i = pattern s i := by
  let u := Finset.Ico 1 k
  have h (i) (hi : i ∈ u) : 0 < i := (Finset.mem_Ico.mp hi).1
  choose! r cr spec using fun i hi => local_choice s i (h i hi)
  have hp : (u:Set ℕ).Pairwise (Function.onFun Nat.Coprime prime) :=
    fun i _ j _ ne => (Nat.coprime_primes (prime_spec i) (prime_spec j)).mpr
      (ordered.injective.ne ne)
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r prime u
    (fun i _ => (prime_spec i).ne_zero) hp
  let m := ∏ i ∈ u, prime i
  have cm : Nat.Coprime 4 m := by
    refine Nat.coprime_prod_right_iff.mpr fun i hi => ?_
    exact ((Nat.coprime_primes Nat.prime_two (prime_spec i)).mpr (odd_prime (h i hi)).symm).pow_left 2
  obtain ⟨b,hb,bd⟩ := Nat.chineseRemainder cm 3 a
  have sd (i) (hi : i ∈ u) : b ≡ r i [MOD prime i] :=
    (bd.of_dvd (Finset.dvd_prod_of_mem prime hi)).trans (ha i hi)
  have cb : b.Coprime (4*m) := by
    apply Nat.Coprime.mul_right
    · exact hb.gcd_eq.trans (by decide)
    · exact Nat.coprime_prod_right_iff.mpr fun i hi => (sd i hi).gcd_eq.trans (cr i hi)
  have mp : 0 < m := Finset.prod_pos fun i _ => (prime_spec i).pos
  obtain ⟨p,hN,pp,e⟩ := Nat.forall_exists_prime_gt_and_modEq N (by positivity) cb
  have g : p%4 = 3 := (e.of_dvd (dvd_mul_right ..)).trans hb
  let P : Parameter := ⟨p,pp,g⟩
  refine ⟨P,hN,?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · rw [profile,pattern,prime,Nat.nth_prime_zero_eq_two,P.splits.at_two,ite_eq_left rfl]
  · have l : i ∈ u := Finset.mem_Ico.mpr ⟨pos,hi⟩
    exact spec i l P ((e.of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem prime l) 4)).trans
      (sd i l))

end PrimonParity.RealFamily
