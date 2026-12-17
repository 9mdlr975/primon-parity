import PrimonParity.GeneralEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# One-sided regular variation and normalized derivatives

The index α is positive for growth of order δ^(−α). The ratio
hypothesis permits a slowly varying factor. The two derivative limits
are consequences of monotonicity in the open half-line.
-/

noncomputable section
open Real Filter Topology Set
namespace PrimonParity

def RegularGrowth (Z : ℝ → ℝ) (c α : ℝ) :=
  ∀ r : ℝ, 0 < r → Tendsto (fun x => Z (c + r*(x-c)) / Z x) (𝓝[>] c) (𝓝 (r^(-α)))

namespace RegularGrowth

variable {Z : ℝ → ℝ} {c α : ℝ}

private theorem right_scale {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => c + r*(x-c)) (𝓝[>] c) (𝓝[>] c) := by
  have h : Tendsto (fun x => x) (𝓝[>] c) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((h.sub_const c).const_mul r).const_add c
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact lt_add_of_pos_right _ (mul_pos hr (sub_pos.mpr hx))

theorem of_power {K : ℝ} (hk : 0 < K)
    (h : Tendsto (fun x => (x-c)^α * Z x) (𝓝[>] c) (𝓝 K)) : RegularGrowth Z c α := by
  intro r hr
  have d := ((h.comp (right_scale hr)).div h hk.ne').div_const (r^α)
  rw [div_self hk.ne',one_div,← rpow_neg hr.le] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have p := sub_pos.mpr (show c < x from hx)
  simp only [Function.comp_apply,Pi.div_apply,add_sub_cancel_left,mul_rpow hr.le p.le]
  have v := Real.rpow_pos_of_pos hr α
  have w := Real.rpow_pos_of_pos p α
  rw [div_eq_mul_inv (_ * _ * Z _) (_ * Z _), mul_inv]
  field_simp

theorem diverges (g : RegularGrowth Z c α) (hp : 0 < α) (pos : ∀ x, c < x → 0 < Z x)
    (a : AntitoneOn Z (Ioi c)) : Tendsto Z (𝓝[>] c) atTop := by
  have u : ¬BddAbove (Z '' Ioi c) := by
    intro d
    have hi : c < c+1 := by linarith
    have h := (pos _ hi).trans_le (le_csSup d (mem_image_of_mem Z hi))
    have t := a.tendsto_nhdsGT d
    have l := (t.comp (right_scale (by norm_num : (0:ℝ)<2))).div t h.ne'
    rw [div_self h.ne'] at l
    exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2)
      (neg_neg_of_pos hp)).ne (tendsto_nhds_unique (g 2 (by norm_num)) l)
  apply tendsto_atTop.mpr
  intro w
  obtain ⟨_,⟨x,hx,rfl⟩,hw⟩ := not_bddAbove_iff.mp u w
  filter_upwards [Ioo_mem_nhdsGT (show c < x from hx)] with y hy
  exact hw.le.trans (a hy.1 hx hy.2.le)

private theorem secants {f g : ℝ → ℝ} {x y : ℝ}
    (d : ∀ r, 0 < r → HasDerivAt f (g r) r) (m : MonotoneOn g (Ioi 0))
    (hx : 0 < x) (h : x < y) : g x ≤ slope f x y ∧ slope f x y ≤ g y := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g h
    (fun _ hr => (d _ (hx.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun _ hr => d _ (hx.trans hr.1))
  rw [slope_def_field,← e]
  exact ⟨m hx (hx.trans ht.1) ht.1.le,m (hx.trans ht.1) (hx.trans h) ht.2.le⟩

/-- Pointwise convergence together with monotone derivatives forces
derivative convergence at differentiability points of the limit. -/
theorem derivative_limit {ι : Type*} {l : Filter ι} {F G : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ r, 0 < r → Tendsto (fun i => F i r) l (𝓝 (f r)))
    (hm : ∀ᶠ i in l, (∀ r, 0 < r → HasDerivAt (F i) (G i r) r) ∧ MonotoneOn (G i) (Ioi 0))
    {x p : ℝ} (hx : 0 < x) (hd : HasDerivAt f p x) : Tendsto (fun i => G i x) l (𝓝 p) := by
  have H (r : ℝ) (hr : 0 < r) :
      Tendsto (fun i => slope (F i) x r) l (𝓝 (slope f x r)) := by
    simp only [slope_def_field]
    exact ((h r hr).sub (h x hx)).div_const _
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have g : ∀ᶠ r in 𝓝[<] x, r ∈ Ioo 0 x := Ioo_mem_nhdsLT hx
    obtain ⟨r,hr,w⟩ := (g.and ((hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE x)).eventually
      (lt_mem_nhds ha))).exists
    filter_upwards [(H r hr.1).eventually (lt_mem_nhds w),hm] with i hi hmi
    rw [slope_comm] at hi
    exact hi.trans_le (secants hmi.1 hmi.2 hr.1 hr.2).2
  · intro a ha
    obtain ⟨r,w,hr⟩ := (((hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)).eventually
      (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
    filter_upwards [(H r (hx.trans hr)).eventually (gt_mem_nhds w),hm] with i hi hmi
    exact (secants hmi.1 hmi.2 hx hr).1.trans_lt hi

private theorem lift {F D : ℝ → ℝ} (pos : ∀ x, c < x → 0 < Z x)
    (d : ∀ x, c < x → HasDerivAt F (D x) x) (m : MonotoneOn D (Ioi c))
    {n : ℕ} {f : ℝ → ℝ} (h : ∀ r, 0 < r →
      Tendsto (fun x => (x-c)^n * F (c + r*(x-c)) / Z x) (𝓝[>] c) (𝓝 (f r)))
    {r y : ℝ} (hr : 0 < r) (hd : HasDerivAt f y r) :
    Tendsto (fun x => (x-c)^(n+1) * D (c + r*(x-c)) / Z x) (𝓝[>] c) (𝓝 y) := by
  refine derivative_limit (F := fun x t => (x-c)^n * F (c + t*(x-c)) / Z x)
    (G := fun x t => (x-c)^(n+1) * D (c + t*(x-c)) / Z x) h ?_ hr hd
  filter_upwards [self_mem_nhdsWithin] with x hx
  have p := sub_pos.mpr (show c < x from hx)
  have u {t : ℝ} (ht : 0 < t) : c < c+t*(x-c) := lt_add_of_pos_right _ (mul_pos ht p)
  constructor
  · intro t ht
    have e := ((hasDerivAt_id' t).mul_const (x-c)).const_add c
    convert! (((d _ (u ht)).comp t e).const_mul ((x-c)^n)).div_const (Z x) using 1
    rw [pow_succ]
    ring
  · intro t ht w hw htw
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (m (u ht) (u hw)
      (by gcongr)) (pow_nonneg p.le _)) (pos _ hx).le

theorem first (g : RegularGrowth Z c α) (h : PoleShape Z c) (pos : ∀ x, c < x → 0 < Z x)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => (x-c) * deriv Z (c + r*(x-c)) / Z x) (𝓝[>] c)
      (𝓝 (-α * r^(-α-1))) := by
  simpa only [Nat.zero_add,pow_one] using
    lift (n := 0) (f := fun t => t^(-α)) pos (fun _ hx => (h.jet hx).first) h.first
      (fun t ht => by simpa only [pow_zero,one_mul] using g t ht) hr
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne'))

theorem normalized (g : RegularGrowth Z c α) (h : PoleShape Z c) (pos : ∀ x, c < x → 0 < Z x) :
    Tendsto (fun x => (x-c) * deriv Z x / Z x) (𝓝[>] c) (𝓝 (-α)) ∧
    Tendsto (fun x => (x-c)^2 * deriv (deriv Z) x / Z x) (𝓝[>] c) (𝓝 (α*(α+1))) := by
  have E := g.first h pos (by norm_num : (0:ℝ)<1)
  have a : ∀ r : ℝ, 0 < r →
      Tendsto (fun x => (x-c)^1 * -deriv Z (c+r*(x-c)) / Z x) (𝓝[>] c) (𝓝 (α*r^(-α-1))) := by
    intro r hr
    simpa only [pow_one,mul_neg,neg_div,neg_mul,neg_neg] using! (g.first h pos hr).neg
  have t := lift (D := fun x => -deriv (deriv Z) x) pos
    (fun _ hx => (h.jet hx).second.fun_neg)
    (fun _ hx _ hy l => neg_le_neg (h.second hx hy l)) a zero_lt_one
    ((Real.hasDerivAt_rpow_const (Or.inl (one_ne_zero : (1:ℝ) ≠ 0))).const_mul α)
  constructor
  · simpa only [one_mul,add_sub_cancel,add_sub_cancel_left,Real.one_rpow,mul_one] using E
  · have z : -(α*((-α-1)*(1:ℝ)^(-α-1-1))) = α*(α+1) := by rw [one_rpow]; ring
    have t' := t.neg
    rw [z] at t'
    simpa only [one_mul,add_sub_cancel,add_sub_cancel_left,mul_neg,neg_div,neg_neg] using t'

end RegularGrowth
end PrimonParity
