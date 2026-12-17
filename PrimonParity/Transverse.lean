import PrimonParity.TwoPrimes

/-!
# A one-way crossing criterion

A differentiable function whose derivative is negative at each zero
cannot return to the nonnegative half-line after taking a negative
value. No information about the derivative away from its zeros is needed.
-/

open Set Filter Topology
namespace PrimonParity

variable {f : ℝ → ℝ} {c a b x y : ℝ}

private theorem slope_negative (h : deriv f x < 0) :
    ∀ᶠ y in 𝓝[≠] x, (f y - f x) / (y - x) < 0 := by
  have e := (differentiableAt_of_deriv_ne_zero h.ne).hasDerivAt.tendsto_slope
  simpa only [slope_def_field] using e.eventually (gt_mem_nhds h)

private theorem left_positive (e : f x = 0) (h : deriv f x < 0) :
    ∀ᶠ y in 𝓝[<] x, 0 < f y := by
  filter_upwards [(slope_negative h).filter_mono (nhdsLT_le_nhdsNE x), self_mem_nhdsWithin]
    with y hy hyx
  rw [e,sub_zero,div_neg_iff] at hy
  exact (hy.resolve_right fun k => k.2.not_ge (sub_nonpos.mpr (le_of_lt hyx))).1

private theorem right_negative (e : f x = 0) (h : deriv f x < 0) :
    ∀ᶠ y in 𝓝[>] x, f y < 0 := by
  filter_upwards [(slope_negative h).filter_mono (nhdsGT_le_nhdsNE x), self_mem_nhdsWithin]
    with y hy hyx
  rw [e,sub_zero,div_neg_iff] at hy
  exact (hy.resolve_left fun k => k.2.not_ge (sub_nonneg.mpr (le_of_lt hyx))).1

theorem negative_after (hf : ∀ t, c < t → ContinuousAt f t)
    (hd : ∀ t, c < t → f t = 0 → deriv f t < 0)
    (hx : c < x) (hxy : x < y) (h : f x ≤ 0) : f y < 0 := by
  obtain ⟨z,hz,hf₀⟩ : ∃ z ∈ Ioo x y, f z < 0 := by
    have he : ∀ᶠ z in 𝓝[>] x, f z < 0 := by
      rcases h.eq_or_lt with e|l
      · exact right_negative e (hd x hx e)
      · exact mem_nhdsWithin_of_mem_nhds ((hf x hx).eventually (gt_mem_nhds l))
    exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hxy)).and he).exists
  by_contra! hy
  have H : ContinuousOn f (Icc z y) :=
    fun t ht => (hf t ((hx.trans hz.1).trans_le ht.1)).continuousWithinAt
  have hc : IsCompact (Icc z y ∩ f ⁻¹' Ici 0) :=
    isCompact_Icc.of_isClosed_subset (H.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨t,ht⟩ := hc.exists_isLeast ⟨y, ⟨hz.2.le,le_rfl⟩,hy⟩
  have t₀ : 0 ≤ f t := ht.1.2
  have tz : z < t := lt_of_le_of_ne ht.1.1.1 (by rintro rfl; exact hf₀.not_ge t₀)
  have tc := (hx.trans hz.1).trans tz
  have e : ∀ᶠ u in 𝓝[<] t, 0 < f u := by
    rcases t₀.eq_or_lt with e|l
    · exact left_positive e.symm (hd t tc e.symm)
    · exact mem_nhdsWithin_of_mem_nhds ((hf t tc).eventually (lt_mem_nhds l))
  obtain ⟨u,hu,pu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT tz)).and e).exists
  exact hu.2.not_ge (ht.2 ⟨⟨hu.1.le,hu.2.le.trans ht.1.1.2⟩,pu.le⟩)

/-- Strict crossing theorem with an explicit bracket. -/
theorem reversal_of_transverse (hf : ∀ t, c < t → ContinuousAt f t)
    (hd : ∀ t, c < t → f t = 0 → deriv f t < 0)
    (ha : c < a) (hab : a < b) (pa : 0 < f a) (nb : f b < 0) :
    ∃ x ∈ Ioo a b, ReversalAt f c x := by
  have h : ContinuousOn f (Icc a b) :=
    fun _ e => (hf _ (ha.trans_le e.1)).continuousWithinAt
  obtain ⟨x,hx,e⟩ := intermediate_value_Ioo' hab.le h ⟨nb,pa⟩
  have p := ha.trans hx.1
  exact ⟨x,hx,p,e,fun _ hy hyx => lt_of_not_ge fun n =>
    e.ge.not_gt (negative_after hf hd hy hyx n), fun _ hxy => negative_after hf hd p hxy e.le⟩

end PrimonParity
