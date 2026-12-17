import PrimonParity.UniquenessQ

/-!
# Simultaneous strict maxima

The first law gives the two slopes in temperature. The capacity sign
then supplies strict monotonicity on each side, including the endpoint
at which the slope vanishes.
-/

noncomputable section
open Set
namespace PrimonParity

/-- The odd minus even excess of a canonical observable at temperature T. -/
def excess (O : (ℝ → ℝ) → ℝ → ℝ) (P : Sectors) (T : ℝ) :=
  atTemp (O P.minus) T - atTemp (O P.plus) T

/-- A strict global maximum on the physical temperature interval. -/
def StrictPeak (f : ℝ → ℝ) (t : ℝ) : Prop :=
  t ∈ Ioo (0:ℝ) 1 ∧ ∀ T ∈ Ioo (0:ℝ) 1, T ≠ t → f T < f t

theorem StrictPeak.unique {f : ℝ → ℝ} {t : ℝ} (h : StrictPeak f t) :
    ∃! T, T ∈ Ioo (0:ℝ) 1 ∧ IsMaxOn f (Ioo 0 1) T := by
  refine ⟨t,⟨h.1, ?_⟩, ?_⟩
  · rw [isMaxOn_iff]
    intro T hT
    rcases eq_or_ne T t with rfl|hne
    · exact le_rfl
    · exact (h.2 T hT hne).le
  · intro T ht
    exact by_contradiction fun e => (h.2 T ht.1 e).not_ge (isMaxOn_iff.mp ht.2 _ h.1)

private theorem peak_from_deriv {f d : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (df : ∀ T ∈ Ioo (0:ℝ) 1, HasDerivAt f (d T) T)
    (low : ∀ T ∈ Ioo 0 t, 0 < d T) (high : ∀ T ∈ Ioo t 1, d T < 0) : StrictPeak f t := by
  have m : StrictMonoOn f (Ioc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) ?_ ?_
    · exact fun _ h => (df _ ⟨h.1,h.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(df x ⟨hx.1,hx.2.trans ht.2⟩).deriv]
      exact low x hx
  have a : StrictAntiOn f (Ico t 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
    · exact fun _ h => (df _ ⟨ht.1.trans_le h.1,h.2⟩).continuousAt.continuousWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(df x ⟨ht.1.trans hx.1,hx.2⟩).deriv]
      exact high x hx
  refine ⟨ht,fun T hT e => ?_⟩
  rcases e.lt_or_gt with l|g
  · exact m ⟨hT.1,l.le⟩ ⟨ht.1,le_rfl⟩ l
  · exact a ⟨le_rfl,ht.2⟩ ⟨g.le,hT.2⟩ g

theorem excess_first_law {Z : ℝ → ℝ} {T : ℝ} (hT : T ≠ 0)
    (h : Regular Z T⁻¹) (a : Statistics) :
    HasDerivAt (excess energy (sectors Z a)) (excess capacity (sectors Z a) T) T ∧
    HasDerivAt (excess entropy (sectors Z a)) (excess capacity (sectors Z a) T / T) T := by
  have l := first_law hT h a
  have e (O P) : excess O P = fun x => -atTemp (diff O P) x := by
    ext
    simp [excess, diff, atTemp]
  rw [e energy, e entropy, e capacity, neg_div]
  exact ⟨l.1.fun_neg, l.2.fun_neg⟩

theorem CriticalTemperature.maxima {Z : ℝ → ℝ} {t : ℝ} (h : CriticalTemperature Z t)
    (r : ∀ b, 1 < b → Regular Z b) (a : Statistics) :
    StrictPeak (excess energy (sectors Z a)) t ∧ StrictPeak (excess entropy (sectors Z a)) t := by
  have d (T : ℝ) (hT : T ∈ Ioo (0:ℝ) 1) := excess_first_law hT.1.ne' (r _ (temp_inv hT)) a
  have l (T : ℝ) (hT : T ∈ Ioo 0 t) : 0 < excess capacity (sectors Z a) T :=
    sub_pos.mpr (h.low a T hT)
  have u (T : ℝ) (hT : T ∈ Ioo t 1) : excess capacity (sectors Z a) T < 0 :=
    sub_neg.mpr (h.high a T hT)
  exact ⟨peak_from_deriv h.physical (fun x hx => (d x hx).1) l u,
    peak_from_deriv h.physical (fun x hx => (d x hx).2)
      (fun x hx => div_pos (l x hx) hx.1)
      (fun x hx => div_neg_of_neg_of_pos (u x hx) (h.physical.1.trans hx.1))⟩

theorem Model.simultaneous_maxima (M : Model) :
    ∃! t, CriticalTemperature M.Z t ∧ ∀ a,
      StrictPeak (excess energy (sectors M.Z a)) t ∧ StrictPeak (excess entropy (sectors M.Z a)) t := by
  obtain ⟨t,⟨h,_⟩,_⟩ := M.critical
  refine ⟨t, ⟨h, h.maxima fun _ hx => M.regular hx⟩, ?_⟩
  intro T H
  exact (h.unique .boson H.1.physical).mp (sub_eq_zero.mpr (H.1.equal .boson))

theorem simultaneous_maxima :
    ∃! t, CriticalTemperature zeta t ∧ ∀ a,
      StrictPeak (excess energy (sectors zeta a)) t ∧ StrictPeak (excess entropy (sectors zeta a)) t :=
  Model.rational.simultaneous_maxima

end PrimonParity
