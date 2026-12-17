import PrimonParity.Selections

/-!
# Creating a negative interval with a remote block of ordinary primes

Fix any nonempty finite set of low modes. Insert a complete block of
higher modes, leaving a gap. At a point where the new block contributes
exactly one unit of speed, its second moment is at least the smallest
energy of the block. At inverse temperature one the much longer block
has enough total speed to restore the positive sign.
-/

noncomputable section
open Set Real Filter Topology
namespace PrimonParity.Selection
open Prefix

theorem continuous_finite (F : Finset ℕ) {b : ℝ} (hb : 0 < b) :
    ContinuousAt (finiteValue F) b := by
  have m : ContinuousAt (product F) b := by
    refine tendsto_finsetProd (f := fun i t => bias (q i t)) (a := fun i => bias (q i b)) F ?_
    intro i _
    have h : ContinuousAt (q i) b := by unfold q; fun_prop
    change ContinuousAt (fun t => (1 - q i t) / (1 + q i t)) b
    exact (continuousAt_const.sub h).div (continuousAt_const.add h) (by linarith [q_pos i b])
  have d : ContinuousAt (speedSum F) b :=
    tendsto_finsetSum (f := v) (a := fun i => v i b) F (fun i _ => (v_deriv i hb).continuousAt)
  have e : ContinuousAt (accelSum F) b :=
    tendsto_finsetSum (f := w) (a := fun i => w i b) F (fun i _ => (w_deriv i hb).continuousAt)
  exact ((continuousAt_const.add (m.pow 2)).mul (d.pow 2)).sub
    ((continuousAt_const.sub (m.pow 2)).mul e)

theorem product_bounds (F : Finset ℕ) {b : ℝ} (hb : 0 < b) :
    0 < product F b ∧ product F b ≤ 1 := by
  induction F using Finset.induction_on with
  | empty => simp [product]
  | @insert i t hi ih =>
    have a := bias_mem (q_pos i b) (q_lt i hb)
    rw [product, Finset.prod_insert hi, ← product]
    exact ⟨mul_pos a.1 ih.1,(mul_le_of_le_one_left ih.1.le a.2.le).trans ih.2⟩

theorem anchor {F : Finset ℕ} {i : ℕ} (hi : i ∈ F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    product F a ≤ bias (q i b) := by
  have d := bias_mem (q_pos i a) (q_lt i ha)
  have e : q i b ≤ q i a := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hab) (E_pos i).le)
  rw [product, ← Finset.mul_prod_erase _ _ hi, ← product]
  refine (mul_le_of_le_one_right d.1.le (product_bounds _ ha).2).trans ?_
  rw [bias,bias,div_le_div_iff₀ (by linarith [q_pos i a]) (by linarith [q_pos i b])]
  linarith

theorem energy_limit : Tendsto E atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ordered.tendsto_atTop)

theorem small_speed_tail {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n in atTop, ∀ m : ℕ, V m a - V n a < 1 := by
  have t : Monotone (fun k => V k a) := fun _ _ h => V_mono (zero_lt_one.trans ha) h
  have b : BddAbove (Set.range (fun k => V k a)) := by
    refine ⟨rationalPrimes.oddPowers.moment 1 a, ?_⟩
    rintro _ ⟨k,rfl⟩
    change V k a ≤ _
    rw [V_eq k (zero_lt_one.trans ha)]
    exact moment_le k ha 1
  have r := tendsto_atTop_ciSup t b
  filter_upwards [r.eventually (lt_mem_nhds (show (⨆ k, V k a)-1 < ⨆ k, V k a by linarith))]
    with n hn m
  linarith only [hn, le_ciSup b m]

theorem long_block (n : ℕ) :
    ∀ᶠ m in atTop, S m + 1 < V m 1 - V n 1 := by
  have t : Tendsto S atTop atTop := tendsto_atTop_mono next_log_le energy_limit
  filter_upwards [eventually_ge_atTop 15,
    t.eventually (eventually_gt_atTop (2*(V n 1 + 12)))] with m hm h
  have f : 0 ≤ V n 1 := Finset.sum_nonneg fun i _ => (v_pos i zero_lt_one).le
  linarith only [h, prefix_floor hm start.next, start.length,start.speed,f]

private theorem positive_criterion {F : Finset ℕ} {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ i ∈ F, i < m) (g : S m + 1 < speedSum F 1) : 0 < finiteValue F 1 := by
  have e : accelSum F 1 ≤ speedSum F 1 * (S m + 1/3) := by
    rw [speedSum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (max_rate hm le_rfl (h i hi)) (v_pos i zero_lt_one).le
  have v₀ : 0 < speedSum F 1 := by
    have := E_pos m
    linarith [next_log_le m]
  have w₀ : 0 ≤ accelSum F 1 := Finset.sum_nonneg fun i _ => (w_pos i zero_lt_one).le
  have d : accelSum F 1 < speedSum F 1 ^ 2 := by
    rw [sq]
    exact e.trans_lt (mul_lt_mul_of_pos_left (by linarith) v₀)
  unfold finiteValue indicator
  linarith only [d, mul_nonneg (sq_nonneg (product F 1)) (sq_nonneg (speedSum F 1)),
    mul_nonneg (sq_nonneg (product F 1)) w₀]

private theorem negative_criterion {F : Finset ℕ} {b L v₀ m : ℝ} (hb : 0 < b)
    (hv : speedSum F b ≤ v₀) (hw : L ≤ accelSum F b) (hm : product F b ≤ m) (hu : m < 1)
    (hg : 2*v₀^2 < (1-m^2)*L) : finiteValue F b < 0 := by
  have h₀ := (product_bounds F hb).1
  have u := pow_le_one₀ h₀.le (product_bounds F hb).2 (n := 2)
  have pv : 0 ≤ speedSum F b := Finset.sum_nonneg fun i _ => (v_pos i hb).le
  have pw : 0 ≤ accelSum F b := Finset.sum_nonneg fun i _ => (w_pos i hb).le
  have r := sub_nonneg.mpr (pow_le_one₀ (h₀.trans_le hm).le hu.le (n := 2))
  apply sub_neg.mpr
  refine lt_of_le_of_lt (mul_le_mul (by linarith [show product F b ^ 2 ≤ 1 from u] :
    1 + product F b ^ 2 ≤ 2) (pow_le_pow_left₀ pv hv 2) (sq_nonneg _) (by norm_num)) ?_
  exact hg.trans_le (mul_le_mul_of_nonneg_left hw r |>.trans <|
    mul_le_mul_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ h₀.le hm 2) 1) pw)

def block (F : Finset ℕ) (n m : ℕ) := F ∪ Finset.Ico n m

private theorem disjoint_block {F : Finset ℕ} {n : ℕ} (h : ∀ i ∈ F, i < n) (m : ℕ) :
    Disjoint F (Finset.Ico n m) :=
  Finset.disjoint_left.mpr fun i hi hx => (h i hi).not_ge (Finset.mem_Ico.mp hx).1

theorem block_sum {F : Finset ℕ} {n m : ℕ} (h : ∀ i ∈ F, i < n) (hm : n ≤ m) (b : ℝ) :
    speedSum (block F n m) b = speedSum F b + (V m b - V n b) := by
  rw [speedSum,block, Finset.sum_union (disjoint_block h _),Finset.sum_Ico_eq_sub _ hm]
  rfl

private theorem block_positive {F : Finset ℕ} {n m : ℕ} (h : ∀ i ∈ F, i < n)
    (hm : n ≤ m) (hp : 2 ≤ m) (w : S m + 1 < V m 1 - V n 1) :
    0 < finiteValue (block F n m) 1 := by
  apply positive_criterion hp
  · intro i hi
    rcases Finset.mem_union.mp hi with e|e
    · exact (h i e).trans_le hm
    · exact (Finset.mem_Ico.mp e).2
  · rw [block_sum h hm]
    exact w.trans_le (le_add_of_nonneg_left
      (Finset.sum_nonneg fun i _ => (v_pos i zero_lt_one).le))

private theorem block_negative {F : Finset ℕ} {n m i : ℕ} {a b : ℝ}
    (h : ∀ i ∈ F, i < n) (hm : n ≤ m) (hi : i ∈ F) (hb : 1 < b) (hba : b < a)
    (l : 2 * (speedSum F 1 + 1)^2 < (1-bias (q i a)^2)*E n) (e : V m b - V n b = 1) :
    finiteValue (block F n m) b < 0 := by
  have p := zero_lt_one.trans hb
  have h₀ : speedSum F b ≤ speedSum F 1 := by
    apply Finset.sum_le_sum
    intro j _
    rw [v,v,one_mul]
    exact div_le_div_of_nonneg_left (E_pos j).le (sinh_pos_iff.mpr (E_pos j))
      (sinh_le_sinh.mpr (le_mul_of_one_le_left (E_pos j).le hb.le))
  refine negative_criterion p ?_ ?_ (anchor (Finset.mem_union_left _ hi) p hba.le)
    (bias_mem (q_pos i a) (q_lt i (p.trans hba))).2 l
  · rw [block_sum h hm,e]
    exact add_le_add_left h₀ _
  · rw [accelSum,block,Finset.sum_union (disjoint_block h _)]
    refine le_trans ?_ (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => (w_pos j p).le))
    have f : ∑ j ∈ Finset.Ico n m, v j b = 1 := (Finset.sum_Ico_eq_sub _ hm).trans e
    calc
      E n = (∑ j ∈ Finset.Ico n m, v j b) * E n := by rw [f,one_mul]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          ((E_mono.monotone (Finset.mem_Ico.mp hj).1).trans (rate_ge j p)) (v_pos j p).le

/-- Any finite prescription of low modes can be kept while forcing
opposite signs inside an arbitrarily short interval to the right of one. -/
theorem extension {F : Finset ℕ} {i : ℕ} (hi : i ∈ F) {a : ℝ} (ha : 1 < a) :
    ∃ n m : ℕ, (∀ j ∈ F, j < n) ∧ n ≤ m ∧
      ∃ x y : ℝ, 1 < x ∧ x < y ∧ y < a ∧
        0 < finiteValue (block F n m) x ∧ finiteValue (block F n m) y < 0 := by
  have p := zero_lt_one.trans ha
  have d := bias_mem (q_pos i a) (q_lt i p)
  have e := sub_pos.mpr (pow_lt_one₀ d.1.le d.2 (show (2:ℕ) ≠ 0 by decide))
  have l : ∀ᶠ n in atTop, ∀ j ∈ F, j < n :=
    (eventually_all_finite F.finite_toSet).mpr fun j _ => eventually_gt_atTop j
  obtain ⟨n,hf,small,big⟩ := (l.and ((small_speed_tail ha).and (energy_limit.eventually
    (eventually_gt_atTop (2*(speedSum F 1 + 1)^2 / (1 - bias (q i a)^2)))))).exists
  rw [div_lt_iff₀ e, mul_comm (E n)] at big
  obtain ⟨m,hm,hm',hw⟩ := ((eventually_ge_atTop n).and ((eventually_ge_atTop 2).and
    (long_block n))).exists
  have w := block_positive hf hm hm' hw
  have t : ContinuousOn (fun z => V m z - V n z) (Icc 1 a) := by
    intro z hz
    have h := zero_lt_one.trans_le hz.1
    exact ((V_deriv m h).fun_sub (V_deriv n h)).continuousAt.continuousWithinAt
  have positive : 0 < S m := (E_pos m).trans_le (next_log_le m)
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' ha.le t
    (show (1:ℝ) ∈ Ioo (V m a - V n a) (V m 1 - V n 1) from ⟨small m,by linarith⟩)
  have he' := block_negative hf hm hi hy.1 hy.2 big he
  have pos : ∀ᶠ x in 𝓝[>] (1:ℝ), 0 < finiteValue (block F n m) x :=
    mem_nhdsWithin_of_mem_nhds ((continuous_finite _ zero_lt_one).eventually (lt_mem_nhds w))
  obtain ⟨x,hx,g⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hy.1)).and pos).exists
  exact ⟨n,m,hf,hm,x,y,hx.1,hx.2,hy.2,g,he'⟩

end PrimonParity.Selection
