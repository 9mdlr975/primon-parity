import PrimonParity.Variance
import PrimonParity.JetBounds

/-!
# Cold-tail certificates at inverse temperature four

The witnesses are norms (2,3) and (2,5). Bounding −log m by 1/m − 1
turns the cutoff computation into another polynomial inequality.
-/

noncomputable section
open Real Filter Topology
namespace PrimonParity

namespace Fixed

def coldCheck (M : Model) (n : ℕ) :=
  let b := Box.integer 4
  let a := left M b 25
  let r := right M b 25
  (((a.v.mul a.v).mul r.v).scale n).sub (((r.v.sub a.v).mul (a.wr r)).scale 1000)

theorem coldCheck_valid (M : Model) (n : ℕ) (h : (coldCheck M n).pos = true) :
    1000 * (((M.B 4).v - (M.A 4).v) * Jet.wr (M.A 4) (M.B 4)) <
      n * ((M.A 4).v * (M.A 4).v * (M.B 4).v) := by
  have d : Holds (Box.integer 4) 4 := by simpa using Holds.integer 4
  have e : allowed (Box.integer 4) 25 = true := by decide +kernel
  obtain ⟨a,b⟩ := pair_ok M d (by norm_num) e
  have g := ((((a.v.mul a.v).mul b.v).scale n).sub
    (((b.v.sub a.v).mul (a.wr b)).scale 1000)).pos h
  simpa using sub_pos.mp g

theorem log_gap {q n : ℕ} (hq : 0 < q)
    (h : 10 * logHi 2 + n * den < 10 * logLo q) :
    (n:ℝ) / 10 < log q - log 2 := by
  have e : 10 * (logHi 2 : ℝ) + n * (den:ℝ) < 10 * (logLo q : ℝ) := by exact_mod_cast h
  have p := (log_bounds (by decide : 0 < 2)).2
  rw [Nat.cast_ofNat] at p
  apply lt_of_mul_lt_mul_left _ den_real.le
  linarith only [e, p, (log_bounds hq).1]

end Fixed

namespace Model

theorem B_pos (M : Model) {x : ℝ} (h : 1 < x) : 0 < (M.B x).v := by
  simp only [B, Jet.times, Jet.dilate, R_value _ h, D_value]
  have e := correction_pos h
  have d := correction_pos (show 1 < 2*x by linarith)
  have f := (M.regular h).pos
  positivity

theorem mass_derivative (M : Model) {x : ℝ} (h : 1 < x) :
    deriv (orderParam M.Z) x = Jet.wr (M.A x) (M.B x) / (M.B x).v^2 := by
  have d := (M.chart.left h).first.div (M.chart.right h).first (M.chart.nonzero h)
  exact (d.congr_of_eventuallyEq ((lt_mem_nhds h).mono fun _ g => M.chart.repr g)).deriv

end Model

private theorem cutoff_algebra {m v A B W : ℝ} (n : ℕ)
    (hm : 0 < m) (hb : 0 < B) (hv : 0 ≤ v) (em : m = A/B) (ew : m*v = W/B^2)
    (h : 1000 * ((B-A)*W) < n * (A*A*B)) :
    -log m * v < n / (1000:ℝ) := by
  have e := (eq_div_iff hb.ne').mp em
  have w := (eq_div_iff (pow_ne_zero 2 hb.ne')).mp ew
  rw [← e, ← w] at h
  have l : (m⁻¹-1)*v < n / (1000:ℝ) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1000*m^2*B^3 by positivity)
    field_simp
    field_simp at h
    linarith only [h]
  rw [← log_inv]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by positivity)) hv) l

namespace PrimeSystem
variable {ι : Type*} (P : PrimeSystem ι 1)

theorem cutoff_bound {M : Model} (h : M.Z = P.Z) (n : ℕ)
    (test : (Fixed.coldCheck M n).pos = true) :
    P.oddPowers.moment 0 4 * P.oddPowers.moment 1 4 < n / (1000:ℝ) := by
  have h4 : (1:ℝ)<4 := by norm_num
  have R := M.regular h4
  have D : HasD2 (potential M.Z) 4 (-P.oddPowers.moment 1 4) (P.oddPowers.moment 2 4) := by
    rw [h]
    exact P.potential_jet h4
  have e := (mass_jet_of_potential R D).first.deriv
  rw [neg_neg, M.mass_derivative h4] at e
  rw [← P.potential_eq h4, ← h]
  exact cutoff_algebra n R.mass_pos (M.B_pos h4) (P.oddPowers.moment_nn 1 4)
    (M.chart.repr h4) e.symm (Fixed.coldCheck_valid M n test)

section
variable {c : ℝ} (G : PrimeSystem ι c)

theorem initial_level (i : ι) : G.oddPowers.level (i,0) = log (G.norm i) := by
  simp [oddPowers]

theorem initial_term (i : ι) : G.oddPowers.term 0 4 (i,0) = 2 / G.norm i ^ 4 := by
  have hp := zero_lt_one.trans (G.gt_one i)
  rw [Spectrum.term, G.initial_level, pow_zero, mul_one, neg_mul, exp_neg,
    show (4:ℝ) * log (G.norm i) = log (G.norm i ^ 4) by rw [log_pow]; norm_num,
    exp_log (pow_pos hp _)]
  simp [oddPowers, div_eq_mul_inv]

theorem level_floor (h : ∀ i, 2 ≤ G.norm i) (p : ι × ℕ) :
    log 2 ≤ G.oddPowers.level p := by
  refine (log_le_log (by norm_num) (h p.1)).trans ?_
  exact le_mul_of_one_le_left (log_pos (G.gt_one p.1)).le (by simp)

end

theorem cold_from_cutoff [Nonempty ι] {M : Model} (h : M.Z = P.Z)
    (floor : ∀ i, 2 ≤ P.norm i) (i j : ι) {q g n : ℕ}
    (hi : P.norm i = 2) (hj : P.norm j = q) (hq : 2 < q) (hu : q ≤ 8)
    (lower : g / (10:ℝ) < log q - log 2)
    (check : (Fixed.coldCheck M n).pos = true)
    (ineq : ((n:ℝ)/1000)^2 ≤ (2/(2:ℝ)^4)*(2/(q:ℝ)^4)*((g:ℝ)/10)^2)
    {b : ℝ} (hb : 4 ≤ b) (a : Statistics) :
    deltaC (sectors M.Z a) b < 0 := by
  have h4 : (1:ℝ)<4 := by norm_num
  have ne : ((i,0) : ι × ℕ) ≠ (j,0) := by
    intro e
    have H := congrArg (fun z => P.norm z.1) e
    simp only [hi,hj] at H
    exact (show (2:ℝ) < q by exact_mod_cast hq).ne H
  rw [h]
  refine P.cold_tail h4 hb (P.level_floor floor) ne ?_ ?_ a
  · rw [initial_level, initial_level, hi, hj, show 4 * log 2 = log ((2:ℝ)^4) by
      rw [log_pow]; norm_num, ← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    have : (q:ℝ) ≤ 8 := by exact_mod_cast hu
    linarith
  · rw [initial_level, initial_level, initial_term, initial_term, hi, hj]
    exact (pow_lt_pow_left₀ (P.cutoff_bound h n check)
      (mul_nonneg (P.oddPowers.moment_nn _ _) (P.oddPowers.moment_nn _ _)) (by decide : 2 ≠ 0)).trans_le
      (ineq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) lower.le 2)
        (by positivity)))

end PrimeSystem

theorem rational_cold {b : ℝ} (hb : 4 ≤ b) (a : Statistics) :
    deltaC (sectors zeta a) b < 0 := by
  refine rationalPrimes.cold_from_cutoff (M := .rational) rfl
    (fun p => ?_) ⟨2,Nat.prime_two⟩ ⟨3,Nat.prime_three⟩
    (q := 3) (g := 4) (n := 22) ?_ ?_ (by decide) (by decide)
    (Fixed.log_gap (by decide) (by decide +kernel)) (by decide +kernel) (by norm_num) hb a
  · change (2:ℝ) ≤ p.val
    exact_mod_cast p.property.two_le
  · norm_num [rationalPrimes]
  · norm_num [rationalPrimes]

theorem gaussian_cold {b : ℝ} (hb : 4 ≤ b) (a : Statistics) :
    deltaC (sectors gaussianZeta a) b < 0 := by
  refine gaussianSymbol.gas.cold_from_cutoff (M := .gaussian) rfl
    gaussianSymbol.norm_ge_two (.inl ⟨2,Nat.prime_two⟩) (.inl ⟨5,Nat.prime_five⟩)
    (q := 5) (g := 8) (n := 16) ?_ ?_ (by decide) (by decide)
    (Fixed.log_gap (by decide) (by decide +kernel)) (by decide +kernel) (by norm_num) hb a
  · change (if gaussianSymbol.χ 2 = -1 then (2:ℕ) ^ 2 else 2 : ℝ) = 2
    norm_num [gaussianSymbol, ZMod.χ₄_nat_eq_if_mod_four]
  · change (if gaussianSymbol.χ 5 = -1 then (5:ℕ) ^ 2 else 5 : ℝ) = ↑(5:ℕ)
    norm_num [gaussianSymbol, ZMod.χ₄_nat_eq_if_mod_four]

end PrimonParity
