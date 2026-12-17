import PrimonParity.HagedornSurplus

/-!
# The common leading divergence of both sectors
-/

noncomputable section
open Filter Set Real Topology
namespace PrimonParity

/-- A leading coefficient for the log curvature near the critical point. -/
structure Leading (Z : ℝ → ℝ) (c L : ℝ) : Prop where
  good : ∀ᶠ x in 𝓝[>] c, TwiceDiff (logZ Z) x ∧ 0 < Z x
  limit : Tendsto (fun x => (x-c)^2 * deriv (deriv (logZ Z)) x) (𝓝[>] c) (𝓝 L)

variable {f g : ℝ → ℝ} {a b c p q K : ℝ}

theorem Boundary.leading (h : Boundary f c a p q) (ha : 0 < a) : Leading f c 0 := by
  have d := h.smooth.and (h.value.eventually (lt_mem_nhds ha))
  have t : Tendsto (fun x => x) (𝓝[>] c) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨d.mono fun _ e => ⟨e.1.log (ne_of_gt e.2), e.2⟩, ?_⟩
  have s := ((t.sub_const c).pow 2).mul (((h.second.mul h.value).sub (h.first.pow 2)).div
    (h.value.pow 2) (pow_ne_zero _ ha.ne'))
  rw [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul] at s
  apply s.congr'
  filter_upwards [d] with x hx
  rw [show (deriv (deriv (logZ f))) x = _ from (hx.1.jet.log (ne_of_gt hx.2)).second.deriv]
  rfl

namespace Leading

private theorem sum_log (h : TwiceDiff (logZ f) b) (k : TwiceDiff (logZ g) b)
    (e : ∀ᶠ x in 𝓝 b, 0 < f x ∧ 0 < g x) :
    HasD2 (logZ (fun y => f y * g y)) b (deriv (logZ f) b + deriv (logZ g) b)
      (deriv (deriv (logZ f)) b + deriv (deriv (logZ g)) b) :=
  (h.jet.add k.jet).congr (e.mono fun _ hx => log_mul hx.1.ne' hx.2.ne')

private theorem sub_log (h : TwiceDiff (logZ f) b) (k : TwiceDiff (logZ g) b)
    (e : ∀ᶠ x in 𝓝 b, 0 < f x ∧ 0 < g x) :
    HasD2 (logZ (fun y => f y / g y)) b (deriv (logZ f) b - deriv (logZ g) b)
      (deriv (deriv (logZ f)) b - deriv (deriv (logZ g)) b) :=
  (h.jet.sub k.jet).congr (e.mono fun _ hx => log_div hx.1.ne' hx.2.ne')

private theorem near (h : Leading f c a) (k : Leading g c b) :
    ∀ᶠ x in 𝓝[>] c, ∀ᶠ y in 𝓝 x, 0 < f y ∧ 0 < g y := by
  obtain ⟨u,hu,hug⟩ := (nhdsGT_basis c).mem_iff.mp (h.good.and k.good)
  filter_upwards [Ioo_mem_nhdsGT hu] with x hx
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact ⟨(hug hy).1.2, (hug hy).2.2⟩

theorem mul (h : Leading f c a) (k : Leading g c b) :
    Leading (fun x => f x * g x) c (a+b) := by
  constructor
  · filter_upwards [h.good, k.good, h.near k] with x hx kx e
    exact ⟨⟨_, _, sum_log hx.1 kx.1 e⟩, mul_pos hx.2 kx.2⟩
  · apply (h.limit.add k.limit).congr'
    filter_upwards [h.good, k.good, h.near k] with x hx kx e
    rw [(sum_log hx.1 kx.1 e).second.deriv, mul_add]

theorem div (h : Leading f c a) (k : Leading g c b) :
    Leading (fun x => f x / g x) c (a-b) := by
  constructor
  · filter_upwards [h.good, k.good, h.near k] with x hx kx e
    exact ⟨⟨_, _, sub_log hx.1 kx.1 e⟩, div_pos hx.2 kx.2⟩
  · apply (h.limit.sub k.limit).congr'
    filter_upwards [h.good, k.good, h.near k] with x hx kx e
    rw [(sub_log hx.1 kx.1 e).second.deriv, mul_sub]

theorem two (c : ℝ) : Leading (fun _ => 2) c 0 := by
  refine ⟨Eventually.of_forall fun _ => ⟨⟨_, _, HasD2.const _ (log 2)⟩, by norm_num⟩, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards with x
  rw [show deriv (deriv (logZ (fun _ => 2))) x = 0 from (HasD2.const x (log 2)).second.deriv,
    mul_zero]

theorem heat (h : Leading f c a) :
    Tendsto (fun x => (x-c)^2 * capacity f x) (𝓝[>] c) (𝓝 (c^2 * a)) := by
  have d : Tendsto (fun x => x) (𝓝[>] c) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact ((d.pow 2).mul h.limit).congr fun _ => mul_left_comm ..

end Leading

namespace Critical
variable (H : Critical f c K)
include H

theorem leading : Leading f c 1 := by
  constructor
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨⟨_, _, (H.shape.jet hx).log (H.positive hx).ne'⟩, H.positive hx⟩
  · have d := (((H.shape.second_limit H.pole).mul H.pole).sub
      ((H.shape.first_limit H.pole).pow 2)).div (H.pole.pow 2) (pow_ne_zero 2 H.residue.ne')
    rw [show (2*K*K - (-K)^2) / K^2 = 1 by have := H.residue; field_simp; ring] at d
    apply d.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp := H.positive hx
    have hd := sub_pos.mpr (show c < x from hx)
    have e := ((H.shape.jet hx).log hp.ne').second.deriv
    change deriv (deriv (logZ f)) x = _ at e
    rw [e, Pi.div_apply]
    field_simp

theorem total_leading (a : Statistics) : Leading (total f a) c 1 := by
  cases a
  · exact H.leading
  · have e := H.leading.div (H.doubled.leading (H.positive (by linarith [H.cpos])))
    rw [sub_zero] at e
    exact e

theorem sectors_leading (a : Statistics) :
    Leading (sectors f a).plus c 1 ∧ Leading (sectors f a).minus c 1 := by
  have e := (H.total_leading a).div (Leading.two c)
  rw [sub_zero] at e
  have p := e.mul (H.mass_boundary.one_add.leading (by norm_num))
  have m := e.mul ((H.mass_boundary.scale (-1)).one_add.leading (by norm_num))
  rw [add_zero] at p m
  refine ⟨p, ?_⟩
  simpa only [sectors, neg_one_mul, sub_eq_add_neg] using m

theorem divergence (a : Statistics) :
    Tendsto (fun x => (x-c)^2 * capacity (sectors f a).plus x) (𝓝[>] c) (𝓝 (c^2)) ∧
    Tendsto (fun x => (x-c)^2 * capacity (sectors f a).minus x) (𝓝[>] c) (𝓝 (c^2)) := by
  simpa only [mul_one] using And.intro (H.sectors_leading a).1.heat (H.sectors_leading a).2.heat

end Critical
end PrimonParity
