import PrimonParity.TwoPrimes

/-!
# Existence for arbitrary finite spectra with a unique lightest mode

After subtracting the lowest energy line the log contrast is negative
and tends to zero at both ends. Three applications of the mean value
theorem force a change of curvature. Neither primality nor an arithmetic
spacing hypothesis enters this argument.
-/

noncomputable section
open Real Filter Topology Set
namespace PrimonParity

private theorem line_bend {f : ℝ → ℝ} (d : ∀ x, 0 < x → TwiceDiff f x)
    (h : ∀ x, 0 < x → f x < 0)
    (l : Tendsto f (𝓝[>] 0) (𝓝 0)) (r : Tendsto f atTop (𝓝 0)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ 0 < deriv (deriv f) a ∧ deriv (deriv f) b < 0 := by
  have first {x y : ℝ} (hx : 0 < x) (hy : x < y) :=
    exists_deriv_eq_slope f hy
      (fun _ ht => (d _ (hx.trans_le ht.1)).cont.continuousWithinAt)
      (fun _ ht => (d _ (hx.trans ht.1)).jet.first.differentiableAt.differentiableWithinAt)
  have second {x y : ℝ} (hx : 0 < x) (hy : x < y) :=
    exists_deriv_eq_slope (deriv f) hy
      (fun _ ht => (d _ (hx.trans_le ht.1)).jet.second.continuousAt.continuousWithinAt)
      (fun _ ht => (d _ (hx.trans ht.1)).jet.second.differentiableAt.differentiableWithinAt)
  obtain ⟨x,hx,h₁⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1))).and
    (l.eventually (lt_mem_nhds (h 1 zero_lt_one)))).exists
  obtain ⟨y,hy,h₂⟩ := ((eventually_gt_atTop 1).and (r.eventually (lt_mem_nhds (h 1 zero_lt_one)))).exists
  obtain ⟨s,hs,e⟩ := first hx.1 hx.2
  obtain ⟨t,ht,g⟩ := first zero_lt_one hy
  have u : deriv f s < 0 := e.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr h₁) (sub_pos.mpr hx.2))
  have v : 0 < deriv f t := g.symm ▸ div_pos (sub_pos.mpr h₂) (sub_pos.mpr hy)
  obtain ⟨z,hz⟩ := exists_gt (y + (-f y)/deriv f t)
  have yz : y < z := lt_of_le_of_lt (le_add_of_nonneg_right
    (div_pos (neg_pos.mpr (h _ (zero_lt_one.trans hy))) v).le) hz
  obtain ⟨w,hw,k⟩ := first (zero_lt_one.trans hy) yz
  have p : deriv f w < deriv f t := by
    rw [k,div_lt_iff₀ (sub_pos.mpr yz)]
    have b : -f y / deriv f t < z-y := by linarith
    rw [div_lt_iff₀ v] at b
    linarith [h z ((zero_lt_one.trans hy).trans yz)]
  obtain ⟨a,ha,da⟩ := second (hx.1.trans hs.1) (hs.2.trans ht.1)
  obtain ⟨b,hb,db⟩ := second (zero_lt_one.trans ht.1) (ht.2.trans hw.1)
  refine ⟨a,b,(hx.1.trans hs.1).trans ha.1,ha.2.trans hb.1,?_,?_⟩
  · rw [da]
    exact div_pos (sub_pos.mpr (u.trans v)) (sub_pos.mpr (hs.2.trans ht.1))
  · rw [db]
    exact div_neg_of_neg_of_pos (sub_neg.mpr p) (sub_pos.mpr (ht.2.trans hw.1))

namespace PrimeSystem

variable {ι : Type*} [Fintype ι] (P : PrimeSystem ι 0) (i : ι)

private def remainder (b : ℝ) := contrast (orderParam P.Z) b - b * log (P.norm i)

omit [Fintype ι] in
private theorem remainder_jet {b : ℝ} (h : 0 < b) :
    HasD2 (P.remainder i) b
      (deriv (contrast (orderParam P.Z)) b - log (P.norm i))
      (deriv (deriv (contrast (orderParam P.Z))) b) := by
  let _ : Nonempty ι := ⟨i⟩
  have R := P.regular h
  have d : TwiceDiff (contrast (orderParam P.Z)) b :=
    ⟨_,_,contrast_jet R.mass.jet R.mass_pos R.lt⟩
  simpa only [one_mul,mul_zero,zero_mul,add_zero,sub_zero] using!
    d.jet.sub ((HasD2.ident b).mul (HasD2.const b (log (P.norm i))))

omit [Fintype ι] in
private theorem q_cold : Tendsto (fun b => P.q b i) atTop (𝓝 0) := by
  simp_rw [q_exp, neg_mul]
  exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (log_pos (P.gt_one i)))

omit [Fintype ι] in
private theorem bias_cold : Tendsto (fun b => bias (P.q b i)) atTop (𝓝 1) := by
  have d := P.q_cold i
  simpa using! (d.const_sub 1).div (d.const_add 1) (by norm_num)

private theorem mass_cold : Tendsto (orderParam P.Z) atTop (𝓝 1) := by
  have d := tendsto_finsetProd (a := fun _ => (1:ℝ)) (f := fun i b => bias (P.q b i))
    Finset.univ (fun i _ => P.bias_cold i)
  rw [Finset.prod_const_one] at d
  exact d.congr' ((eventually_gt_atTop 0).mono fun _ hb => (P.mass_product hb).symm)

omit [Fintype ι] in
private theorem q_ratio {j : ι} (h : P.norm i < P.norm j) :
    Tendsto (fun b => P.q b j / P.q b i) atTop (𝓝 0) := by
  have d := sub_pos.mpr (log_lt_log (zero_lt_one.trans (P.gt_one i)) h)
  apply (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const d)).congr
  intro b
  rw [q_exp, q_exp, ← exp_sub]
  simp only [Function.comp_apply,id_eq]
  congr 1
  ring

omit [Fintype ι] in
private theorem rest_small (s : Finset ι) (hs : ∀ j ∈ s, P.norm i < P.norm j) :
    Tendsto (fun b => (1-∏ j ∈ s, bias (P.q b j))/P.q b i) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have d := P.q_ratio i (hs j (Finset.mem_insert_self ..))
    have t := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    have g := ((d.const_mul 2).div ((P.q_cold j).const_add 1) (by norm_num)).add
      ((P.bias_cold j).mul t)
    norm_num at g
    apply g.congr'
    filter_upwards with b
    have a := P.q_pos b i
    have r := P.q_pos b j
    rw [Finset.prod_insert hj,bias]
    field_simp
    ring

omit [Fintype ι] in
private theorem log_form {b : ℝ} (hb : 0 < b) :
    P.remainder i b = log ((1+orderParam P.Z b) / ((1-orderParam P.Z b)/P.q b i)) := by
  let _ : Nonempty ι := ⟨i⟩
  have h := P.regular hb
  have a := (sub_pos.mpr h.lt).ne'
  have p := (P.q_pos b i).ne'
  rw [remainder,contrast,log_div (by linarith [h.mass_pos]) (div_ne_zero a p),log_div a p,
    q_exp,log_exp]
  ring

private theorem cold_limit (h : ∀ j, j ≠ i → P.norm i < P.norm j) :
    Tendsto (P.remainder i) atTop (𝓝 0) := by
  classical
  have l := P.rest_small i (Finset.univ.erase i) (fun j hj => h j (Finset.mem_erase.mp hj).1)
  have g := ((tendsto_const_nhds (x := (2:ℝ))).div ((P.q_cold i).const_add 1)
    (by norm_num)).add ((P.bias_cold i).mul l)
  norm_num at g
  have d : Tendsto (fun b => (1-orderParam P.Z b)/P.q b i) atTop (𝓝 2) := by
    apply g.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    have a := P.q_pos b i
    rw [P.mass_product hb,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),bias]
    field_simp
    ring
  have H := (((P.mass_cold.const_add 1).div d (by norm_num)).log (by norm_num))
  norm_num at H
  exact H.congr' ((eventually_gt_atTop 0).mono fun _ hb => (P.log_form i hb).symm)

private theorem mass_warm [Nonempty ι] : Tendsto (orderParam P.Z) (𝓝[>] 0) (𝓝 0) := by
  have g (j : ι) : Tendsto (fun b => bias (P.q b j)) (𝓝[>] 0) (𝓝 0) := by
    have qj : Tendsto (fun b => P.q b j) (𝓝[>] 0) (𝓝 1) := by
      simp_rw [q_exp]
      have t : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (t.neg.mul_const (log (P.norm j))).rexp
    simpa using! (qj.const_sub 1).div (qj.const_add 1) (by norm_num)
  have d := tendsto_finsetProd (a := fun _ => (0:ℝ)) (f := fun j b => bias (P.q b j))
    Finset.univ (fun j _ => g j)
  rw [Finset.prod_const, Finset.card_univ, zero_pow Fintype.card_ne_zero] at d
  exact d.congr' (eventually_mem_nhdsWithin.mono fun _ h => (P.mass_product h).symm)

private theorem warm_limit : Tendsto (P.remainder i) (𝓝[>] 0) (𝓝 0) := by
  let _ : Nonempty ι := ⟨i⟩
  have H := P.mass_warm
  have t : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simpa using! (((H.const_add 1).log (by norm_num)).sub ((H.const_sub 1).log (by norm_num))).sub
    (t.mul_const (log (P.norm i)))

omit [Fintype ι] in
private theorem prod_bound (s : Finset ι) {b : ℝ} (hb : 0 < b) :
    (∏ j ∈ s, bias (P.q b j)) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj]
    have h := bias_mem (P.q_pos b j) (P.q_lt hb j)
    exact (mul_le_of_le_one_right h.1.le ih).trans h.2.le

private theorem remainder_neg [Nontrivial ι] {b : ℝ} (hb : 0 < b) : P.remainder i b < 0 := by
  classical
  have r := P.regular hb
  have e := bias_mem (P.q_pos b i) (P.q_lt hb i)
  obtain ⟨j,hj⟩ := exists_ne i
  have m : orderParam P.Z b < bias (P.q b i) := by
    rw [P.mass_product hb, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    apply mul_lt_of_lt_one_right e.1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)]
    have g := bias_mem (P.q_pos b j) (P.q_lt hb j)
    exact (mul_le_of_le_one_right g.1.le (P.prod_bound _ hb)).trans_lt g.2
  have q := P.q_pos b i
  have a := r.mass_pos
  have c := sub_pos.mpr r.lt
  rw [P.log_form i hb]
  apply log_neg (by positivity)
  rw [div_lt_one (by positivity),lt_div_iff₀ q]
  rw [bias,lt_div_iff₀ (by positivity)] at m
  linarith

/-- Every finite system with at least two modes and a unique lowest
energy has a strict change of sign, at some positive temperature. -/
theorem finite_reversal [Nontrivial ι] (h : ∀ j, j ≠ i → P.norm i < P.norm j) :
    ∃ a t b : ℝ, 0 < a ∧ a < t ∧ t < b ∧ ∀ σ, 0 < deltaC (sectors P.Z σ) a ∧
      deltaC (sectors P.Z σ) t = 0 ∧ deltaC (sectors P.Z σ) b < 0 := by
  obtain ⟨a,b,ha,hab,p,q⟩ := line_bend
    (fun _ h => ⟨_,_,P.remainder_jet i h⟩) (fun _ h => P.remainder_neg i h)
    (P.warm_limit i) (P.cold_limit i h)
  rw [(P.remainder_jet i ha).second.deriv] at p
  rw [(P.remainder_jet i (ha.trans hab)).second.deriv] at q
  have pa (σ) : 0 < deltaC (sectors P.Z σ) a := by
    rw [deltaC_eq (P.regular ha)]
    exact mul_pos (pow_pos ha 2) p
  have nb (σ) : deltaC (sectors P.Z σ) b < 0 := by
    rw [deltaC_eq (P.regular (ha.trans hab))]
    exact mul_neg_of_pos_of_neg (pow_pos (ha.trans hab) 2) q
  obtain ⟨t,ht,e⟩ := intermediate_value_Ioo' hab.le
    ((P.continuous_deltaC .boson).mono (show Icc a b ⊆ Ioi 0 from fun _ g => ha.trans_le g.1))
    ⟨nb .boson, pa .boson⟩
  have v := P.regular (ha.trans ht.1)
  exact ⟨a,t,b,ha,ht.1,ht.2,fun σ => ⟨pa σ,by rwa [deltaC_eq v] at e ⊢,nb σ⟩⟩

theorem distinct_reversal [Nontrivial ι] (h : Function.Injective P.norm) :
    ∃ a t b : ℝ, 0 < a ∧ a < t ∧ t < b ∧ ∀ σ, 0 < deltaC (sectors P.Z σ) a ∧
      deltaC (sectors P.Z σ) t = 0 ∧ deltaC (sectors P.Z σ) b < 0 := by
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ P.norm Finset.univ_nonempty
  exact P.finite_reversal m fun j hj => lt_of_le_of_ne (hm j (Finset.mem_univ j))
    (h.ne hj.symm)

end PrimeSystem

/-- For two ordered modes the crossing is unique, and its location relative
to unit temperature is decided by the parity at inverse temperature one. -/
theorem Pair.threshold (P : PrimeSystem (Fin 2) 0) (h : P.norm 0 < P.norm 1) :
    ∃! b, 0 < b ∧ orderParam P.Z b = log (P.norm 0) / log (P.norm 1) ∧
      (1 < b ↔ orderParam P.Z 1 < log (P.norm 0) / log (P.norm 1)) ∧
      ∀ σ, ReversalAt (deltaC (sectors P.Z σ)) 0 b := by
  have e (j : Fin 2) (hj : j ≠ 0) : P.norm 0 < P.norm j := by
    rw [show j = 1 by omega]
    exact h
  obtain ⟨a,b,_,ha,hb,_,g⟩ := P.finite_reversal 0 e
  have d := ha.trans hb
  have z := (g .boson).2.1
  rw [← sign_eq_zero_iff,Pair.sign P h d, sign_eq_zero_iff] at z
  have f : orderParam P.Z b = log (P.norm 0) / log (P.norm 1) := by
    rw [eq_div_iff (log_pos (P.gt_one 1)).ne', mul_comm]
    exact (sub_eq_zero.mp z).symm
  have r := Pair.reversal P h d z
  refine ⟨b,⟨d,f,?_,r⟩,fun t ht => ((r .boson).unique ht.1).mp (ht.2.2.2 .boson).zero⟩
  rw [← f]
  exact (P.mass_strict.lt_iff_lt (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr d)).symm

end PrimonParity
