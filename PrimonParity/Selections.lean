import PrimonParity.Truncations
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Selections of ordinary primes

Each bit selects a different ordinary prime. At a fixed inverse temperature
above one the first three odd-power moments are continuous in the product
topology, by domination by the complete rational spectrum.
-/

noncomputable section
open Set Filter Topology Real
namespace PrimonParity.Selection
open Prefix

abbrev Mask := ℕ → Bool
abbrev Indices (s : Mask) := {i // s i = true}

def all : PrimeSystem ℕ 1 where
  norm i := prime i
  gt_one i := by linarith [p_ge i]
  nonneg := zero_le_one
  summable hb := (Real.summable_nat_rpow.mpr (neg_lt_neg hb)).comp_injective ordered.injective

def gas (s : Mask) : PrimeSystem (Indices s) 1 where
  norm i := prime i.val
  gt_one i := all.gt_one i.val
  nonneg := zero_le_one
  summable hb := (all.summable hb).subtype _

theorem distinct (s : Mask) : Function.Injective (gas s).norm := by
  intro i j e
  change (prime i.val : ℝ) = prime j.val at e
  exact Subtype.ext (ordered.injective (by exact_mod_cast e))

theorem ordinary (s : Mask) (i : Indices s) :
    ∃ p : ℕ, p.Prime ∧ (gas s).norm i = p := ⟨prime _,prime_spec _,rfl⟩

def selectedMoment (s : Mask) (n : ℕ) (b : ℝ) := (gas s).oddPowers.moment n b

private def weighted (n : ℕ) (b : ℝ) (s : Mask) (i : ℕ × ℕ) :=
  if s i.1 then all.oddPowers.term n b i else 0

private theorem moment_sum (s : Mask) (n : ℕ) (b : ℝ) :
    selectedMoment s n b = ∑' i, weighted n b s i := by
  let f : Indices s × ℕ → ℕ × ℕ := fun i => (i.1.val,i.2)
  have h : Function.Injective f := by
    rintro ⟨⟨i,hi⟩,p⟩ ⟨⟨j,hj⟩,q⟩ e
    simp [f] at e
    simp [e]
  have sub : Function.support (weighted n b s) ⊆ Set.range f := by
    rintro ⟨i,j⟩ e
    by_cases hi : s i = true
    · exact ⟨(⟨i,hi⟩,j),rfl⟩
    · exact (e (by simp [weighted,hi])).elim
  rw [← h.tsum_eq sub]
  refine tsum_congr fun i => ?_
  simp only [weighted,f,i.1.property,↓reduceIte]
  rfl

theorem continuous_moment (n : ℕ) {b : ℝ} (hb : 1 < b) :
    Continuous (fun s => selectedMoment s n b) := by
  simp_rw [moment_sum]
  rw [continuous_iff_continuousAt]
  intro s
  apply tendsto_tsum_of_dominated_convergence (all.oddPowers.summable n hb)
  · intro i
    have t : Continuous (fun y : Bool => if y then all.oddPowers.term n b i else 0) :=
      continuous_of_discreteTopology
    exact (t.comp (continuous_apply i.1)).continuousAt
  · filter_upwards with u i
    unfold weighted
    split
    · rw [Real.norm_of_nonneg (all.oddPowers.term_nn _ _ _)]
    · rw [norm_zero]; exact all.oddPowers.term_nn ..

def testValue (s : Mask) (b : ℝ) :=
  indicator (exp (-selectedMoment s 0 b)) (selectedMoment s 1 b) (selectedMoment s 2 b)

theorem continuous_test {b : ℝ} (hb : 1 < b) : Continuous (fun s => testValue s b) := by
  have u := (continuous_moment 0 hb).neg.rexp
  have v := continuous_moment 1 hb
  have w := continuous_moment 2 hb
  unfold testValue indicator
  exact ((continuous_const.add (u.pow 2)).mul (v.pow 2)).sub
    ((continuous_const.sub (u.pow 2)).mul w)

theorem gas_sign (s : Mask) [Nonempty (Indices s)] {b : ℝ} (hb : 1 < b) (a : Statistics) :
    SignType.sign (deltaC (sectors (gas s).Z a) b) = SignType.sign (testValue s b) := by
  have h := (gas s).regular hb
  rw [sign_indicator h (zero_lt_one.trans hb) ((gas s).potential_jet hb), testValue,
    selectedMoment, ← (gas s).potential_eq hb, exp_neg_potential h]
  rfl

def bits (S : Finset ℕ) : Mask := fun i => decide (i ∈ S)

def speedSum (S : Finset ℕ) (b : ℝ) := ∑ i ∈ S, v i b
def accelSum (S : Finset ℕ) (b : ℝ) := ∑ i ∈ S, w i b
def product (S : Finset ℕ) (b : ℝ) := ∏ i ∈ S, bias (q i b)

def finiteValue (S : Finset ℕ) (b : ℝ) := indicator (product S b) (speedSum S b) (accelSum S b)

theorem bits_nonempty {S : Finset ℕ} (h : S.Nonempty) : Nonempty (Indices (bits S)) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨⟨i,by simpa [bits]⟩⟩

def finiteEquiv (S : Finset ℕ) : Indices (bits S) ≃ S :=
  Equiv.subtypeEquivRight fun i => by simp [bits]

instance finite_index (S : Finset ℕ) : Fintype (Indices (bits S)) :=
  Fintype.ofEquiv S (finiteEquiv S).symm

theorem finite_sign {S : Finset ℕ} (h : S.Nonempty) {b : ℝ} (hb : 1 < b) :
    SignType.sign (testValue (bits S) b) = SignType.sign (finiteValue S b) := by
  let _ := bits_nonempty h
  have a : ∀ i : Indices (bits S), (gas (bits S)).q b i = q (finiteEquiv S i).val b :=
    fun i => (q_eq i.val b).symm
  have d : ∀ i : Indices (bits S), log ((gas (bits S)).norm i) = E (finiteEquiv S i).val := fun _ => rfl
  rw [← gas_sign (bits S) hb .boson, (gas (bits S)).finite_sign hb, finiteValue,
    product, speedSum, accelSum]
  simp_rw [a,d]
  rw [← Finset.prod_coe_sort S, ← Finset.sum_coe_sort S (fun i => v i b),
    ← Finset.sum_coe_sort S (fun i => w i b)]
  rw [← (finiteEquiv S).prod_comp (fun i => bias (q i.val b)),
    ← (finiteEquiv S).sum_comp (fun i => v i.val b),
    ← (finiteEquiv S).sum_comp (fun i => w i.val b)]
  simp_rw [fun i => v_eq i (zero_lt_one.trans hb), fun i => w_eq i (zero_lt_one.trans hb)]

end PrimonParity.Selection
