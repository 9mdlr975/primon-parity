import PrimonParity.Laplace

/-!
# Differentiation of a one-sided pole

A difference quotient at two fixed relative distances from the pole squeezes
the derivative whenever that derivative is monotone. We apply this twice,
so no differentiable extension through the pole is needed.
-/

noncomputable section
open Filter Set Topology
namespace PrimonParity

variable {c K : ℝ} {f d : ℝ → ℝ}

private theorem rescale_right {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => c + r * (x-c)) (𝓝[>] c) (𝓝[>] c) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have H : Tendsto (fun x => c + r * (x-c)) (𝓝[>] c) (𝓝 (c + r * (c-c))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.sub_const c)))
    simpa using H
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact lt_add_of_pos_right _ (mul_pos hr (sub_pos.mpr hx))

private theorem rescaled_limit {n : ℕ}
    (h : Tendsto (fun x => (x-c)^n * f x) (𝓝[>] c) (𝓝 K)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => (x-c)^n * f (c + r * (x-c))) (𝓝[>] c) (𝓝 (K / r^n)) := by
  apply ((h.comp (rescale_right hr)).div_const (r^n)).congr'
  filter_upwards with x
  simp only [Function.comp_apply, add_sub_cancel_left, mul_pow]
  field_simp

private theorem slope_limit {n : ℕ}
    (h : Tendsto (fun x => (x-c)^n * f x) (𝓝[>] c) (𝓝 K)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => (x-c)^(n+1) * ((f (c + r*(x-c)) - f x) / (c + r*(x-c) - x)))
      (𝓝[>] c) (𝓝 (slope (fun t => K / t^n) 1 r)) := by
  rw [slope_def_field, one_pow, div_one]
  apply (((rescaled_limit h hr).sub h).div_const (r-1)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxc : 0 < x-c := sub_pos.mpr hx
  rw [show c + r*(x-c) - x = (r-1)*(x-c) by ring, pow_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring_nf
  field_simp
  ring

private theorem bound_slope (hd : ∀ x, c < x → HasDerivAt f (d x) x)
    (hm : MonotoneOn d (Ioi c)) {x y : ℝ} (hx : c < x) (hy : x < y) :
    d x ≤ (f y - f x) / (y - x) ∧ (f y - f x) / (y - x) ≤ d y := by
  obtain ⟨z,hz,h⟩ := exists_hasDerivAt_eq_slope f d hy
    (fun a ha => (hd a (hx.trans_le ha.1)).continuousAt.continuousWithinAt)
    (fun a ha => hd a (hx.trans ha.1))
  rw [← h]
  exact ⟨hm hx (hx.trans hz.1) hz.1.le, hm (hx.trans hz.1) (hx.trans hy) hz.2.le⟩

/-- One-sided monotone density lemma for a pole of arbitrary natural order. -/
theorem pole_derivative {n : ℕ} (h : Tendsto (fun x => (x-c)^n * f x) (𝓝[>] c) (𝓝 K))
    (hd : ∀ x, c < x → HasDerivAt f (d x) x) (hm : MonotoneOn d (Ioi c)) :
    Tendsto (fun x => (x-c)^(n+1) * d x) (𝓝[>] c) (𝓝 (-n * K)) := by
  have D : HasDerivAt (fun t : ℝ => K / t^n) (-n * K) 1 := by
    have H := (hasDerivAt_const (1:ℝ) K).div ((hasDerivAt_id' (1:ℝ)).pow n)
      (by simp)
    convert H using 1
    simp
    ring
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
    obtain ⟨r,hr,h₀,h₁⟩ := (((D.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)).eventually
      (lt_mem_nhds ha)).and (hpos.and self_mem_nhdsWithin)).exists
    filter_upwards [(slope_limit h h₀).eventually (lt_mem_nhds hr), self_mem_nhdsWithin] with x hx hxc
    have hx' : 0 < x-c := sub_pos.mpr hxc
    have h₁' : r < 1 := h₁
    have l : c < c+r*(x-c) := lt_add_of_pos_right _ (mul_pos h₀ hx')
    have u : c+r*(x-c) < x := by nlinarith
    apply lt_of_lt_of_le hx
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx'.le _)
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact (bound_slope hd hm l u).2
  · intro a ha
    obtain ⟨r,hr,h₁⟩ := (((D.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 1)).eventually
      (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    have h₁' : 1 < r := h₁
    filter_upwards [(slope_limit h (zero_lt_one.trans h₁')).eventually (gt_mem_nhds hr),
      self_mem_nhdsWithin] with x hx hxc
    have hx' : 0 < x-c := sub_pos.mpr hxc
    have l : x < c+r*(x-c) := by nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bound_slope hd hm hxc l).1
      (pow_nonneg hx'.le _)) hx

/-- The sole asymptotic hypothesis at the boundary. -/
def SimplePole (f : ℝ → ℝ) (c K : ℝ) :=
  Tendsto (fun x => (x-c) * f x) (𝓝[>] c) (𝓝 K)

theorem PoleShape.first_limit (s : PoleShape f c) (h : SimplePole f c K) :
    Tendsto (fun x => (x-c)^2 * deriv f x) (𝓝[>] c) (𝓝 (-K)) := by
  simpa using pole_derivative (n := 1) (K := K) (f := f) (by simpa [SimplePole] using h)
    (fun _ hx => (s.jet hx).first) s.first

theorem PoleShape.second_limit (s : PoleShape f c) (h : SimplePole f c K) :
    Tendsto (fun x => (x-c)^3 * deriv (deriv f) x) (𝓝[>] c) (𝓝 (2 * K)) := by
  have h' : Tendsto (fun x => (x-c)^2 * -deriv f x) (𝓝[>] c) (𝓝 K) := by
    simpa only [mul_neg, neg_neg] using (s.first_limit h).neg
  have d := pole_derivative h' (d := fun x => -deriv (deriv f) x)
    (fun _ hx => (s.jet hx).second.fun_neg) (fun _ ha _ hb hab => neg_le_neg (s.second ha hb hab))
  simpa using d.neg

end PrimonParity
