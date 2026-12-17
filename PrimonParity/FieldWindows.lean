import PrimonParity.SplitBlock

/-!
# Sign changes in quadratic splitting profiles

A new split block produces a window of opposite signs after any fixed
finite pattern. The quadratic field is chosen only after fixing finitely
many such windows.
-/

noncomputable section
open Filter Real Set Topology
namespace PrimonParity.RealFamily
open Prefix Selection

private theorem positive_test {s : Config} {b : ℝ} (hb : 1 < b)
    (h : totalMode s 2 b < totalMode s 1 b ^ 2) : 0 < scoreOf s b := by
  unfold scoreOf indicator
  linarith only [h,mul_nonneg (sq_nonneg (biasOf s b)) (mode_nonneg s 2 hb),
    mul_nonneg (sq_nonneg (biasOf s b)) (sq_nonneg (totalMode s 1 b))]

private theorem negative_test {s : Mask} {a b V W : ℝ} (hb : 1 < b) (h : b < a)
    (v : totalMode (pattern s) 1 b ≤ V) (w : W ≤ totalMode (pattern s) 2 b)
    (e : 2*V^2 < (1-exp (-mode 0 a 0)^2)*W) : scoreOf (pattern s) b < 0 := by
  have d := anchored s hb h.le
  have u := exp_lt_one_iff.mpr (neg_neg_of_pos (mode_zero_pos 0 (zero_lt_one.trans (hb.trans h))))
  have t : 0 < biasOf (pattern s) b := exp_pos _
  have p := pow_le_pow_left₀ t.le d 2
  have l := pow_lt_one₀ (exp_pos _).le u
    (show (2:ℕ) ≠ 0 by decide)
  have H : 1+biasOf (pattern s) b^2 ≤ 2 := by linarith
  apply sub_neg.mpr
  have a₀ := mul_le_mul H (pow_le_pow_left₀ (mode_nonneg _ _ hb) v 2)
    (sq_nonneg _) (by norm_num)
  exact (a₀.trans_lt e).trans_le ((mul_le_mul_of_nonneg_left w (sub_nonneg.mpr l.le)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left p 1) (mode_nonneg _ _ hb)))

private theorem positive_block (s : Mask) {k n m : ℕ} {b : ℝ}
    (hk : 1 ≤ k) (hn : k ≤ n) (hm : n ≤ m) (hp : 2 ≤ m) (hb : 1 < b)
    (e : S m + 1 + background k 2 < V m b - V n b) :
    0 < scoreOf (pattern (fill s k n m)) b := by
  apply positive_test hb
  have H := (speed_bounds s hk hn hm hb).1
  have G := (accel_bounds s hk hn hm hb).2
  have D := (block_rates hm hp hb).2
  have x := background_nn k 2
  have y := (E_pos m).trans_le (next_log_le m)
  have a : 1 < V m b - V n b := by linarith
  have h : 0 ≤ 2 * (V m b - V n b) := by linarith
  refine G.trans_lt (lt_of_lt_of_le ?_ (pow_le_pow_left₀ h H 2))
  nlinarith only [D,mul_lt_mul_of_pos_right e (by linarith : 0 < V m b - V n b),x,
    mul_nonneg x (sub_nonneg.mpr a.le), a,sq_nonneg (V m b - V n b)]

private theorem sufficiently_long (k n : ℕ) :
    ∀ᶠ m in atTop, S m + 1 + background k 2 < V m 1 - V n 1 := by
  have t : Tendsto S atTop atTop := tendsto_atTop_mono next_log_le energy_limit
  filter_upwards [eventually_ge_atTop 15,
    t.eventually (eventually_gt_atTop (2*(V n 1 + background k 2 + 12)))] with m hm h
  have f : 0 ≤ V n 1 := Finset.sum_nonneg fun i _ => (v_pos i zero_lt_one).le
  linarith only [h,prefix_floor hm start.next,start.length,start.speed,f,background_nn k 2]

theorem window (s : Mask) {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 1 < a) :
    ∃ t : Mask, (∀ i < k, t i = s i) ∧ Changes (scoreOf (pattern t)) a := by
  have u := exp_lt_one_iff.mpr (neg_neg_of_pos (mode_zero_pos 0 (zero_lt_one.trans ha)))
  have p := sub_pos.mpr (pow_lt_one₀ (exp_pos _).le u (show (2:ℕ) ≠ 0 by decide))
  obtain ⟨n,hn,small,big⟩ := ((eventually_ge_atTop k).and ((small_speed_tail ha).and
    (energy_limit.eventually
      (eventually_gt_atTop (2*(2+background k 1)^2 / (1 - exp (-mode 0 a 0)^2)))))).exists
  rw [div_lt_iff₀ p, mul_comm (E n)] at big
  obtain ⟨m,hm,h₂,hv⟩ := ((eventually_ge_atTop n).and ((eventually_ge_atTop 2).and
    (sufficiently_long k n))).exists
  have t (b : ℝ) (h : 0 < b) : ContinuousAt (fun x => V m x - V n x) b :=
    ((V_deriv m h).fun_sub (V_deriv n h)).continuousAt
  have pos : 1 < V m 1 - V n 1 := by
    linarith [background_nn k 2, (E_pos m).trans_le (next_log_le m)]
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo' ha.le (f := fun x => V m x - V n x)
    (fun x hx => (t x (zero_lt_one.trans_le hx.1)).continuousWithinAt)
    (show (1:ℝ) ∈ Ioo (V m a - V n a) (V m 1 - V n 1) from ⟨small m,pos⟩)
  change V m y - V n y = 1 at he
  have w : ∀ᶠ x in 𝓝[>] (1:ℝ), S m + 1 + background k 2 < V m x - V n x :=
    mem_nhdsWithin_of_mem_nhds ((t 1 zero_lt_one).eventually (lt_mem_nhds hv))
  obtain ⟨x,hx,H⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hy.1)).and w).exists
  refine ⟨fill s k n m,fun i hi => by simp [fill,hi], x,y,hx.1,hx.2,hy.2,
    positive_block s hk hn hm h₂ hx.1 H, negative_test hy.1 hy.2 ?_ ?_ big⟩
  · linarith only [(speed_bounds s hk hn hm hy.1).2,he]
  · have d := (block_rates hm h₂ hy.1).1
    rw [he,mul_one] at d
    linarith only [d,(accel_bounds s hk hn hm hy.1).1,E_pos n]

theorem window_open (a : ℝ) : IsOpen {s : Mask | Changes (scoreOf (pattern s)) a} := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨x,y,hx,hxy,hy,p,q⟩
  filter_upwards [((score_cont hx).comp pattern_cont).continuousAt.eventually (lt_mem_nhds p),
    ((score_cont (hx.trans hxy)).comp pattern_cont).continuousAt.eventually (gt_mem_nhds q)]
    with t pt qt
  exact ⟨x,y,hx,hxy,hy,pt,qt⟩

theorem window_dense {a : ℝ} (ha : 1 < a) :
    Dense {s : Mask | Changes (scoreOf (pattern s)) a} := by
  intro s
  choose t et h using fun n : ℕ => window s (Nat.succ_pos n) ha
  exact mem_closure_of_tendsto
    (bits_tendsto (t := t) (fun n i hi => et n i (by omega))) (Eventually.of_forall h)

theorem recurrent_pattern : ∃ s : Mask, ReentersAtOne (scoreOf (pattern s)) := by
  have h : Dense (⋂ n : ℕ, {s : Mask | Changes (scoreOf (pattern s)) (1+1/(n+1:ℝ))}) :=
    dense_iInter_of_isOpen (fun _ => window_open _) (fun _ => window_dense (by simp; positivity))
  obtain ⟨s,hs⟩ := h.nonempty
  refine ⟨s,fun a ha => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
  obtain ⟨x,y,hx,g,hy,p,q⟩ := mem_iInter.mp hs n
  exact ⟨x,y,hx,g,hy.trans (by linarith),p,q⟩

end PrimonParity.RealFamily
