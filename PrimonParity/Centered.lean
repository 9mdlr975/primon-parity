import PrimonParity.FiniteMoments
import PrimonParity.Rational

/-!
# Unnormalized centred second moments

The extra energy weight corresponds to differentiation of the potential.
Before division by V the centred moment is monotone both in the prime
cutoff and in inverse temperature. Its centre can be chosen freely.
-/

noncomputable section
open Real Function
namespace PrimonParity

namespace Spectrum
variable {ι κ : Type*} {c d a b : ℝ} (S : Spectrum ι c)

def centered (b t : ℝ) := S.moment 3 b - 2*t*S.moment 2 b + t^2*S.moment 1 b

theorem center_sum (hb : c < b) (t : ℝ) :
    HasSum (fun i => S.term 1 b i * (S.level i - t)^2) (S.centered b t) := by
  refine (((S.summable 3 hb).hasSum.sub ((S.summable 2 hb).hasSum.mul_left (2*t))).add
    ((S.summable 1 hb).hasSum.mul_left (t^2))).congr_fun fun i => ?_
  unfold term
  ring

theorem center_anti (ha : c < a) (hab : a ≤ b) (t : ℝ) :
    S.centered b t ≤ S.centered a t := by
  have h := S.center_sum ha t
  have k := S.center_sum (ha.trans_le hab) t
  rw [← k.tsum_eq, ← h.tsum_eq]
  exact k.summable.tsum_le_tsum (fun i =>
    mul_le_mul_of_nonneg_right (S.term_anti 1 i hab) (sq_nonneg _)) h.summable

theorem center_embedding (T : Spectrum κ d) (hb : c < b) (hd : d < b) (t : ℝ)
    (f : ι → κ) (hf : Injective f) (hl : ∀ i, S.level i = T.level (f i))
    (hw : ∀ i, S.weight i = T.weight (f i)) : S.centered b t ≤ T.centered b t := by
  have h := S.center_sum hb t
  have k := T.center_sum hd t
  rw [← h.tsum_eq, ← k.tsum_eq]
  exact h.summable.tsum_le_tsum_of_inj f hf
    (fun _ _ => mul_nonneg (T.term_nn ..) (sq_nonneg _))
    (fun i => by rw [term,term,hl i,hw i]) k.summable

theorem moment_embedding (T : Spectrum κ d) (hb : c < b) (hd : d < b) (n : ℕ)
    (f : ι → κ) (hf : Injective f) (hl : ∀ i, S.level i = T.level (f i))
    (hw : ∀ i, S.weight i = T.weight (f i)) : S.moment n b ≤ T.moment n b :=
  (S.summable n hb).tsum_le_tsum_of_inj f hf (fun _ _ => T.term_nn ..)
    (fun i => by rw [term,term,hl i,hw i]) (T.summable n hd)

end Spectrum

theorem PrimeSystem.odd_center_le {ι : Type*} {c b : ℝ} (P : PrimeSystem ι c)
    (hb : c < b) (t : ℝ) : P.oddPowers.centered b t ≤ 2 * P.allPowers.centered b t := by
  let f : ι × ℕ → ι × ℕ := fun p => (p.1,2*p.2)
  have hf : Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    simp [f] at h
    exact Prod.ext h.1 h.2
  have h := P.oddPowers.center_sum hb t
  have k := (P.allPowers.center_sum hb t).mul_left 2
  rw [← h.tsum_eq, ← k.tsum_eq]
  refine h.summable.tsum_le_tsum_of_inj f hf
    (fun _ _ => mul_nonneg (by norm_num) (mul_nonneg (P.allPowers.term_nn ..) (sq_nonneg _)))
    ?_ k.summable
  intro i
  simp only [Spectrum.term, f, oddPowers, allPowers, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

namespace Prefix

variable {k m : ℕ} {a b : ℝ}

def X (k : ℕ) (b t : ℝ) := R k b - 2*t*W k b + t^2*V k b

theorem X_eq (k : ℕ) (hb : 0 < b) (t : ℝ) : X k b t = (truncation k).oddPowers.centered b t := by
  rw [X, Spectrum.centered, R_eq k hb, W_eq k hb, V_eq k hb]

theorem X_anti (k : ℕ) (ha : 0 < a) (hab : a ≤ b) (t : ℝ) : X k b t ≤ X k a t := by
  rw [X_eq k ha t, X_eq k (ha.trans_le hab) t]
  exact (truncation k).oddPowers.center_anti ha hab t

theorem X_sum (k : ℕ) (b t : ℝ) : X k b t =
    ∑ i ∈ Finset.range k, v i b * ((rate i b - t)^2 + v i b^2) := by
  rw [X, R, W, V, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [r,w]; ring

theorem X_mono (hb : 0 < b) (h : m ≤ k) (t : ℝ) : X m b t ≤ X k b t := by
  rw [X_sum, X_sum]
  exact Finset.sum_mono_set_of_nonneg (fun _ => mul_nonneg (v_pos _ hb).le
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) (Finset.range_mono h)

def inject (k : ℕ) : Fin k × ℕ → Nat.Primes × ℕ :=
  fun z => (⟨prime z.1,prime_spec z.1⟩,z.2)

theorem injective (k : ℕ) : Injective (inject k) := by
  intro i j e
  exact Prod.ext (Fin.ext (ordered.injective (congrArg (fun z => z.1.val) e))) (congrArg (fun z : Nat.Primes × ℕ => z.2) e)

theorem X_le (k : ℕ) (hb : 1 < b) (t : ℝ) : X k b t ≤ rationalPrimes.oddPowers.centered b t := by
  have h₀ := zero_lt_one.trans hb
  rw [X_eq k h₀]
  exact (truncation k).oddPowers.center_embedding rationalPrimes.oddPowers h₀ hb t
    (inject k) (injective k) (fun _ => rfl) (fun _ => rfl)

theorem moment_le (k : ℕ) (hb : 1 < b) (n : ℕ) :
    (truncation k).oddPowers.moment n b ≤ rationalPrimes.oddPowers.moment n b :=
  (truncation k).oddPowers.moment_embedding rationalPrimes.oddPowers (zero_lt_one.trans hb)
    hb n (inject k) (injective k) (fun _ => rfl) (fun _ => rfl)

theorem via_center (hk : 0 < k) (hb : 0 < b) (t : ℝ) (h : X k b t < V k b ^ 3) :
    transverse k b := by
  have e := mul_lt_mul_of_pos_left h (V_pos hk hb)
  rw [transverse]
  unfold X at e
  linarith only [e, sq_nonneg (W k b - t * V k b)]

theorem var_iff {v w r y : ℝ} (h : 0 < v) :
    r - 2*(w/v)*w + (w/v)^2*v < y ↔ r*v - w^2 < y*v := by
  rw [← mul_lt_mul_iff_left₀ h]
  field_simp
  constructor <;> intro e <;> linarith

/-- A test over an entire rectangle in the prime cutoff and inverse temperature. -/
theorem rectangle {l u : ℝ} {i j : ℕ} (hi : 0 < i) (hl : 0 < l) (ik : i ≤ k) (kj : k ≤ j)
    (lb : l ≤ b) (bu : b ≤ u)
    (bound : R j l * V j l - W j l^2 < V i u^3 * V j l) : transverse k b := by
  have hb := hl.trans_le lb
  have h := (var_iff (V_pos (hi.trans_le (ik.trans kj)) hl)).mpr bound
  let t := W j l / V j l
  refine via_center (hi.trans_le ik) hb t ?_
  have v := (V_anti i hb bu).trans (V_mono hb ik)
  exact ((X_mono hb kj t).trans (X_anti j hl lb t)).trans_lt
    (h.trans_le (pow_le_pow_left₀ (V_pos hi (hb.trans_le bu)).le v 3))

theorem negative_rectangle {l u : ℝ} {i j : ℕ} (hi : 0 < i) (hl : 0 < l)
    (ik : i ≤ k) (kj : k ≤ j) (lb : l ≤ b) (bu : b ≤ u)
    (bound : indicator (mass i u) (V j l) (W i u) < 0) : score k b < 0 := by
  have hb := hl.trans_le lb
  have hu := hb.trans_le bu
  have hk := hi.trans_le ik
  have m := (mass_anti hi hb ik).trans (mass_mono hi hb bu)
  have v := (V_mono hb kj).trans (V_anti j hl lb)
  have w := (W_anti i hb bu).trans (W_mono hb ik)
  have p := pow_le_pow_left₀ (mass_pos hk hb).le m 2
  refine lt_of_le_of_lt (sub_le_sub ?_ ?_) bound
  · exact mul_le_mul (add_le_add_right p 1) (pow_le_pow_left₀ (V_pos hk hb).le v 2)
      (sq_nonneg _) (by positivity)
  · exact mul_le_mul (sub_le_sub_left p 1) w (W_pos hi hu).le
      (sub_nonneg.mpr (pow_le_one₀ (mass_pos hk hb).le (mass_lt hk hb).le))

end Prefix
end PrimonParity
