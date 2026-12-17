import PrimonParity.RegularVariation
import PrimonParity.Divergence

/-!
# A scaling law for regularly varying Euler gases

The leading coefficient of the scaled difference changes sign at
growth index 1/2. At equality the scaled difference vanishes. The case
of a simple pole has index 1 and gives the finite surplus.
-/

noncomputable section
open Filter Set Topology Real
namespace PrimonParity

variable {Z : ℝ → ℝ} {c α : ℝ}

private theorem log_limits (g : RegularGrowth Z c α) (h : PoleShape Z c)
    (p : ∀ x, c < x → 0 < Z x) :
    Tendsto (fun x => (x-c)*deriv (logZ Z) x) (𝓝[>] c) (𝓝 (-α)) ∧
    Tendsto (fun x => (x-c)^2*deriv (deriv (logZ Z)) x) (𝓝[>] c) (𝓝 α) := by
  obtain ⟨d,e⟩ := g.normalized h p
  constructor
  · apply d.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [show deriv (logZ Z) x = _ from ((h.jet hx).log (p x hx).ne').first.deriv,mul_div_assoc]
  · have t := e.sub (d.pow 2)
    rw [show α*(α+1)-(-α)^2 = α by ring] at t
    apply t.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have u := p x hx
    rw [show deriv (deriv (logZ Z)) x = _ from ((h.jet hx).log u.ne').second.deriv]
    field_simp

private theorem log_double_limits (hc : 0 < c) (h : PoleShape Z c) (p : ∀ x, c < x → 0 < Z x) :
    Tendsto (fun x => (x-c)*deriv (logZ Z) (2*x)) (𝓝[>] c) (𝓝 0) ∧
    Tendsto (fun x => (x-c)^2*deriv (deriv (logZ Z)) (2*x)) (𝓝[>] c) (𝓝 0) := by
  have a : c < 2*c := by linarith
  have e : Tendsto (fun x => x) (𝓝[>] c) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t := e.const_mul 2
  have d := (e.sub_const c)
  rw [sub_self] at d
  have r := ((h.jet a).first.continuousAt.tendsto.comp t)
  have s := ((h.jet a).second.continuousAt.tendsto.comp t)
  have w := (h.cont a).tendsto.comp t
  constructor
  · have l := d.mul (s.div r (p _ a).ne')
    rw [zero_mul] at l
    apply l.congr'
    filter_upwards [t.eventually (lt_mem_nhds a)] with x hx
    rw [show deriv (logZ Z) (2*x) = _ from ((h.jet hx).log (p _ hx).ne').first.deriv]
    rfl
  · have l := (d.pow 2).mul (((w.mul r).sub (s.pow 2)).div (r.pow 2) (pow_ne_zero _ (p _ a).ne'))
    rw [zero_pow (by decide : 2 ≠ 0),zero_mul] at l
    apply l.congr'
    filter_upwards [t.eventually (lt_mem_nhds a)] with x hx
    rw [show deriv (deriv (logZ Z)) (2*x) = _ from ((h.jet hx).log (p _ hx).ne').second.deriv]
    rfl

theorem potential_d2 (Z : ℝ → ℝ) {x : ℝ} (h : Regular Z x) :
    HasD2 (potential Z) x (2*deriv (logZ Z) x - deriv (logZ Z) (2*x)*2)
      (2*deriv (deriv (logZ Z)) x - deriv (deriv (logZ Z)) (2*x)*2^2) := by
  have d := (h.smooth.log h.pos.ne').jet.scale 2
  have e := (h.smooth₂.log h.pos₂.ne').jet.dilate
  apply (d.sub e).congr
  filter_upwards [h.smooth.cont.eventually_ne h.pos.ne',
    h.smooth₂.twice.cont.eventually_ne h.pos₂.ne'] with y hy gy
  change Z (2*y) ≠ 0 at gy
  rw [potential_eq_log,log_div (pow_ne_zero _ hy) gy, log_pow, Nat.cast_ofNat]
  rfl

namespace PrimeSystem
variable {ι : Type*} (P : PrimeSystem ι c)

theorem antitone : AntitoneOn P.Z (Ioi c) := by
  intro x hx y hy h
  rw [P.Z_eq hx, P.Z_eq hy]
  exact Real.exp_le_exp.mpr (P.allPowers.anti 0 hx hy h)

theorem mass_limit (h : 0 < α) (g : RegularGrowth P.Z c α) (hc : 0 < c) :
    Tendsto (orderParam P.Z) (𝓝[>] c) (𝓝 0) := by
  have e : Tendsto (fun x => x) (𝓝[>] c) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t := (P.shape.jet (show c < 2*c by linarith)).first.continuousAt.tendsto.comp (e.const_mul 2)
  have u := g.diverges h (fun _ => P.positive) P.antitone
  exact t.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp u)

variable [Nonempty ι]

theorem potential_limits (hc : 0 < c) (g : RegularGrowth P.Z c α) :
    Tendsto (fun x => (x-c)*deriv (potential P.Z) x) (𝓝[>] c) (𝓝 (-2*α)) ∧
    Tendsto (fun x => (x-c)^2*deriv (deriv (potential P.Z)) x) (𝓝[>] c) (𝓝 (2*α)) := by
  obtain ⟨a,b⟩ := log_limits g P.shape (fun _ => P.positive)
  obtain ⟨d,e⟩ := log_double_limits hc P.shape (fun _ => P.positive)
  constructor
  · have h := (a.const_mul 2).sub (d.mul_const 2)
    rw [zero_mul,sub_zero,mul_neg] at h
    rw [neg_mul]
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(potential_d2 _ (P.regular hx)).first.deriv]
    ring
  · have h := (b.const_mul 2).sub (e.mul_const (2^2))
    rw [zero_mul,sub_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [(potential_d2 _ (P.regular hx)).second.deriv]
    ring

theorem scaled_identity {x : ℝ} (hx : c < x) (σ : Statistics) :
    (x-c)^2 * P.Z x^2 * deltaC (sectors P.Z σ) x =
      2*x^2*P.Z (2*x)/(1-orderParam P.Z x^2) *
      ((1+orderParam P.Z x^2)/(1-orderParam P.Z x^2) *
        ((x-c)*deriv (potential P.Z) x)^2 -
        (x-c)^2*deriv (deriv (potential P.Z)) x) := by
  have h := P.regular hx
  have d := h.mass_pos
  have e := sub_pos.mpr (pow_lt_one₀ d.le h.lt (show (2:ℕ) ≠ 0 by decide))
  have A : P.Z x^2 * orderParam P.Z x = P.Z (2*x) :=
    mul_div_cancel₀ _ (pow_ne_zero _ h.pos.ne')
  rw [universal_criterion h,test,coth_potential h,sinh_potential h]
  conv_rhs => rw [← A]
  field_simp

/-- Universal leading coefficient under regular variation. The normalization
does not require a choice of slowly varying factor. -/
theorem regular_surplus (hc : 0 < c) (h : 0 < α) (g : RegularGrowth P.Z c α) (σ : Statistics) :
    Tendsto (fun x => (x-c)^2 * P.Z x^2 * deltaC (sectors P.Z σ) x)
      (𝓝[>] c) (𝓝 (4*α*(2*α-1)*c^2 * P.Z (2*c))) := by
  have e : Tendsto (fun x => x) (𝓝[>] c) (𝓝 c) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t := (P.shape.jet (show c < 2*c by linarith)).first.continuousAt.tendsto.comp (e.const_mul 2)
  have m := (P.mass_limit h g hc).pow 2
  have n := m.const_sub 1
  obtain ⟨d,w⟩ := P.potential_limits hc g
  have l := ((((e.pow 2).const_mul 2).mul t).div n (by norm_num)).mul
    (((((m.const_add 1).div n (by norm_num)).mul (d.pow 2))).sub w)
  rw [show 2*c^2*P.Z (2*c)/(1-0^2) * ((1+0^2)/(1-0^2) * (-2*α)^2 - 2*α) =
    4*α*(2*α-1)*c^2*P.Z (2*c) by ring] at l
  exact l.congr' (eventually_mem_nhdsWithin.mono fun _ hx => (P.scaled_identity hx σ).symm)

/-- Power-law specialization, including the vanishing coefficient at α = 1/2. -/
theorem power_surplus (hc : 0 < c) (h : 0 < α) {K : ℝ} (hk : 0 < K)
    (lim : Tendsto (fun x => (x-c)^α * P.Z x) (𝓝[>] c) (𝓝 K)) (σ : Statistics) :
    Tendsto (fun x => (x-c)^(2-2*α) * deltaC (sectors P.Z σ) x) (𝓝[>] c)
      (𝓝 (4*α*(2*α-1)*c^2 * P.Z (2*c) / K^2)) := by
  apply ((P.regular_surplus hc h (RegularGrowth.of_power hk lim) σ).div
    (lim.pow 2) (pow_ne_zero 2 hk.ne')).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp := P.positive hx
  have d := sub_pos.mpr (show c < x from hx)
  rw [Pi.div_apply, rpow_sub d, rpow_two, two_mul, rpow_add d, ← sq]
  field_simp

theorem regular_sign (hc : 0 < c) (h : 0 < α) (g : RegularGrowth P.Z c α)
    (hne : α ≠ 1/2) (σ : Statistics) :
    ∀ᶠ x in 𝓝[>] c, SignType.sign (deltaC (sectors P.Z σ) x) = SignType.sign (2*α-1) := by
  have e := P.regular_surplus hc h g σ
  have p := P.positive (by linarith : c < 2*c)
  have a : ∀ᶠ x in 𝓝[>] c, 0 < (x-c)^2 * P.Z x^2 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos (pow_pos (sub_pos.mpr hx) 2) (pow_pos (P.positive hx) 2)
  rcases lt_or_gt_of_ne hne with l|l
  · have u : 2*α-1 < 0 := by linarith
    have v := mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (show 0 < 4*α by positivity) u)
        (pow_pos hc 2)) p
    filter_upwards [a,e.eventually_lt_const v] with x hx g
    rw [sign_neg u, sign_neg (neg_of_mul_neg_right g hx.le)]
  · have u : 0 < 2*α-1 := by linarith
    have v : 0 < 4*α*(2*α-1)*c^2 * P.Z (2*c) := by positivity
    filter_upwards [a,e.eventually_const_lt v] with x hx g
    rw [sign_pos u,sign_pos (pos_of_mul_pos_right g hx.le)]

private theorem regular_correction (hc : 0 < c) (h : 0 < α) (g : RegularGrowth P.Z c α)
    (a : ℝ) : Leading (fun y => 1 + a * orderParam P.Z y) c 0 := by
  let f := fun y => 1 + a * orderParam P.Z y
  have m := P.mass_limit h g hc
  have l : Tendsto f (𝓝[>] c) (𝓝 1) := by simpa using (m.const_mul a).const_add 1
  have z := l.eventually_const_lt zero_lt_one
  have d : ∀ᶠ x in 𝓝[>] c, HasD2 f x (a * deriv (orderParam P.Z) x)
      (a * deriv (deriv (orderParam P.Z)) x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [zero_add] using! (HasD2.const x 1).add ((P.regular hx).mass.jet.scale a)
  refine ⟨(d.and z).mono (fun _ e => ⟨⟨_,_,e.1.log e.2.ne'⟩,e.2⟩),?_⟩
  obtain ⟨p,q⟩ := P.potential_limits hc g
  have u : Tendsto (fun x => (x-c)*deriv (orderParam P.Z) x) (𝓝[>] c) (𝓝 0) := by
    have E := m.mul p.neg
    rw [zero_mul] at E
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have H := P.regular hx
    rw [(mass_jet_of_potential H H.pot.jet).first.deriv]
    ring
  have v : Tendsto (fun x => (x-c)^2*deriv (deriv (orderParam P.Z)) x) (𝓝[>] c) (𝓝 0) := by
    have E := m.mul ((p.pow 2).sub q)
    rw [zero_mul] at E
    apply E.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have H := P.regular hx
    rw [(mass_jet_of_potential H H.pot.jet).second.deriv]
    ring
  have r := (((v.const_mul a).mul l).sub ((u.const_mul a).pow 2)).div (l.pow 2) (by norm_num)
  norm_num at r
  apply r.congr'
  filter_upwards [d,z] with x hx hp
  change _ = _ * deriv (deriv (logZ f)) x
  rw [Pi.div_apply,show deriv (deriv (logZ f)) x = _ from (hx.log hp.ne').second.deriv]
  ring

/-- The individually divergent sectors retain the growth index. -/
theorem regular_sectors (hc : 0 < c) (h : 0 < α) (g : RegularGrowth P.Z c α)
    (σ : Statistics) :
    Leading (sectors P.Z σ).plus c α ∧ Leading (sectors P.Z σ).minus c α := by
  have l : Leading P.Z c α :=
    ⟨eventually_mem_nhdsWithin.mono (fun _ hx =>
      ⟨(P.regular hx).smooth.log (P.positive hx).ne',P.positive hx⟩),
      (log_limits g P.shape (fun _ => P.positive)).2⟩
  have d : Leading (twice P.Z) c 0 := by
    have w := (log_double_limits hc P.shape (fun _ => P.positive)).2.mul_const (2^2)
    rw [zero_mul] at w
    constructor
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have H := P.regular hx
      exact ⟨H.smooth₂.twice.log H.pos₂.ne',H.pos₂⟩
    · apply w.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have H := P.regular hx
      have E := (H.smooth₂.log H.pos₂.ne').jet.dilate.second.deriv
      change deriv (deriv (logZ (twice P.Z))) x = _ at E
      rw [E,mul_assoc]
  have u : Leading (total P.Z σ) c α := by
    cases σ
    · exact l
    · simpa only [sub_zero] using! l.div d
  have t := u.div (Leading.two c)
  rw [sub_zero] at t
  constructor
  · simpa only [sectors,add_zero,one_mul] using t.mul (P.regular_correction hc h g 1)
  · simpa only [sectors,add_zero,neg_one_mul,sub_eq_add_neg] using t.mul
      (P.regular_correction hc h g (-1))

end PrimeSystem
end PrimonParity
