import PrimonParity.Profile

/-!
# A block of split primes against an inert background

All unprescribed modes outside the new block are inert. Their first two
moments stay bounded down to one because inert prime norms are squares.
-/

noncomputable section
open Real Filter Topology Set
namespace PrimonParity.RealFamily
open Prefix Selection

/-- Keep the first k decisions, split a later block and leave the rest inert. -/
def fill (s : Mask) (k n m i : ℕ) : Bool :=
  if i < k then s i else decide (n ≤ i ∧ i < m)

def background (k j : ℕ) :=
  2 * (∑ i ∈ Finset.range k, mode j 1 i) + 2^j * rationalPrimes.oddPowers.moment j 2

theorem background_nn (k j : ℕ) : 0 ≤ background k j :=
  add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => mode_nn i j zero_lt_one))
    (mul_nonneg (by positivity) (rationalPrimes.oddPowers.moment_nn ..))

variable {b a : ℝ} {k n m : ℕ}

theorem mode_nonneg (c : Config) (j : ℕ) (hb : 1 < b) : 0 ≤ totalMode c j b :=
  tsum_nonneg (fun i => part_pos c j i hb)

theorem anchored (s : Mask) (hb : 1 < b) (h : b ≤ a) :
    biasOf (pattern s) b ≤ exp (-mode 0 a 0) := by
  have d := ((part_sum (pattern s) 0 hb).summable.le_tsum 0
    fun i _ => part_pos _ _ i hb)
  rw [show part (pattern s) 0 b 0 = mode 0 b 0 by simp [part,pattern]] at d
  exact exp_le_exp.mpr (neg_le_neg ((mode_anti 0 0 (zero_lt_one.trans hb) h).trans d))

private theorem cut_sum (f : ℕ → ℝ) (L : Finset ℕ) :
    HasSum (fun i => if i ∈ L then f i else 0) (∑ i ∈ L, f i) := by
  have h : ∀ i ∉ L, (if i ∈ L then f i else 0) = 0 := fun i hi => ite_eq_right hi
  apply (summable_of_ne_finset_zero h).hasSum_iff.mpr
  rw [tsum_eq_sum h]
  exact Finset.sum_congr rfl fun _ hi => ite_eq_left hi

theorem part_split (s : Mask) (hk : 1 ≤ k) (hn : k ≤ n)
    {i : ℕ} (hi : i ∈ Finset.Ico n m) (b : ℝ) (j : ℕ) :
    part (pattern (fill s k n m)) j b i = 2 * mode j b i := by
  have e := Finset.mem_Ico.mp hi
  have l := hn.trans e.1
  have r := hk.trans l
  simp [part,pattern,fill,not_lt.mpr l,show i ≠ 0 by omega,e,two_mul]

theorem block_bounds (s : Mask) (hk : 1 ≤ k) (hn : k ≤ n) (m j : ℕ) (hb : 1 < b) :
    let T := 2 * ∑ i ∈ Finset.Ico n m, mode j b i
    T ≤ totalMode (pattern (fill s k n m)) j b ∧
    totalMode (pattern (fill s k n m)) j b ≤ T + background k j := by
  let c := pattern (fill s k n m)
  have u := part_sum c j hb
  constructor
  · rw [← u.tsum_eq,Finset.mul_sum]
    refine le_trans (le_of_eq ?_) (u.summable.sum_le_tsum (Finset.Ico n m)
      (fun i _ => part_pos c j i hb))
    exact Finset.sum_congr rfl fun i hi => (part_split s hk hn hi b j).symm
  · have e := ((cut_sum (mode j b) (Finset.Ico n m)).mul_left 2).add
      (((cut_sum (mode j 1) (Finset.range k)).mul_left 2).add
        ((mode_sum (by norm_num : (1:ℝ) < 2) j).mul_left (2^j)))
    refine le_trans ?_ (le_of_eq e.tsum_eq)
    rw [← u.tsum_eq]
    apply u.summable.tsum_le_tsum _ e.summable
    intro i
    have w := mode_nn i j zero_lt_one
    have l := mode_nn i j (zero_lt_one.trans hb)
    have v := mode_nn i j (by norm_num : (0:ℝ) < 2)
    have q := mode_anti i j zero_lt_one hb.le
    have f := mul_nonneg (by positivity : (0:ℝ) ≤ 2^j) v
    have g := mul_le_mul_of_nonneg_left
      (mode_anti i j (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ 2*b))
      (by positivity : (0:ℝ) ≤ 2^j)
    by_cases hi : i ∈ Finset.Ico n m
    · rw [ite_eq_left hi, show part c j b i = _ from part_split s hk hn hi b j]
      split <;> linarith
    rw [ite_eq_right hi]
    by_cases t : i < k
    · rw [ite_eq_left (Finset.mem_range.mpr t)]
      unfold part
      split_ifs <;> linarith
    · have e₀ : c i = -1 := by
        simp only [c,pattern,fill,ite_eq_right t,ite_eq_right (show i ≠ 0 by omega)]
        have hn' : ¬ (n ≤ i ∧ i < m) := mt Finset.mem_Ico.mpr hi
        simp [hn']
      rw [ite_eq_right (mt Finset.mem_range.mp t), part,e₀]
      norm_num
      exact mode_anti i j (by norm_num) (by linarith)

theorem speed_bounds (s : Mask) (hk : 1 ≤ k) (hn : k ≤ n) (hm : n ≤ m) (hb : 1 < b) :
    2 * (V m b - V n b) ≤ totalMode (pattern (fill s k n m)) 1 b ∧
    totalMode (pattern (fill s k n m)) 1 b ≤ 2 * (V m b - V n b) + background k 1 := by
  have e := block_bounds s hk hn m 1 hb
  dsimp only at e
  simp_rw [fun i => (mode_jets i (zero_lt_one.trans hb)).1, Finset.sum_Ico_eq_sub _ hm] at e
  exact e

theorem accel_bounds (s : Mask) (hk : 1 ≤ k) (hn : k ≤ n) (hm : n ≤ m) (hb : 1 < b) :
    2 * (W m b - W n b) ≤ totalMode (pattern (fill s k n m)) 2 b ∧
    totalMode (pattern (fill s k n m)) 2 b ≤ 2 * (W m b - W n b) + background k 2 := by
  have e := block_bounds s hk hn m 2 hb
  dsimp only at e
  simp_rw [fun i => (mode_jets i (zero_lt_one.trans hb)).2, Finset.sum_Ico_eq_sub _ hm] at e
  exact e

theorem block_rates (hm : n ≤ m) (h₂ : 2 ≤ m) (hb : 1 < b) :
    E n * (V m b - V n b) ≤ W m b - W n b ∧
    W m b - W n b ≤ (S m + 1/3) * (V m b - V n b) := by
  simp only [V,W,← Finset.sum_Ico_eq_sub _ hm,Finset.mul_sum]
  have h := zero_lt_one.trans hb
  constructor
  · apply Finset.sum_le_sum
    intro i hi
    rw [w,mul_comm (v i b)]
    exact mul_le_mul_of_nonneg_right
      ((E_mono.monotone (Finset.mem_Ico.mp hi).1).trans (rate_ge i h)) (v_pos i h).le
  · apply Finset.sum_le_sum
    intro i hi
    rw [w,mul_comm (v i b)]
    exact mul_le_mul_of_nonneg_right (max_rate h₂ hb.le (Finset.mem_Ico.mp hi).2) (v_pos i h).le

end PrimonParity.RealFamily
