import PrimonParity.Modes

/-!
# Ordered finite moments and transversality

V, W and R are the first three energy moments of the potential.
At a zero of the sign numerator its derivative is strictly negative
provided that the variance of the V-weighted energies is less than V².
-/

noncomputable section
open Real Set Filter Topology
namespace PrimonParity.Prefix

def V (k : ℕ) (b : ℝ) := ∑ i ∈ Finset.range k, v i b
def W (k : ℕ) (b : ℝ) := ∑ i ∈ Finset.range k, w i b
def R (k : ℕ) (b : ℝ) := ∑ i ∈ Finset.range k, r i b

def mass (k : ℕ) := orderParam (truncation k).Z
def score (k : ℕ) (b : ℝ) := indicator (mass k b) (V k b) (W k b)
def transverse (k : ℕ) (b : ℝ) := V k b * R k b - W k b ^ 2 < V k b ^ 4
def safe (k : ℕ) (b : ℝ) := transverse k b ∨ score k b < 0

variable {k m : ℕ} {b a : ℝ}

theorem V_pos (hk : 0 < k) (hb : 0 < b) : 0 < V k b :=
  Finset.sum_pos (fun _ _ => v_pos _ hb) (Finset.nonempty_range_iff.mpr hk.ne')

theorem W_pos (hk : 0 < k) (hb : 0 < b) : 0 < W k b :=
  Finset.sum_pos (fun _ _ => w_pos _ hb) (Finset.nonempty_range_iff.mpr hk.ne')

theorem V_mono (hb : 0 < b) (h : m ≤ k) : V m b ≤ V k b :=
  Finset.sum_mono_set_of_nonneg (fun i => (v_pos i hb).le) (Finset.range_mono h)

theorem W_mono (hb : 0 < b) (h : m ≤ k) : W m b ≤ W k b :=
  Finset.sum_mono_set_of_nonneg (fun i => (w_pos i hb).le) (Finset.range_mono h)

theorem V_deriv (k : ℕ) (hb : 0 < b) : HasDerivAt (V k) (-(W k b)) b := by
  rw [W, ← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (fun i _ => v_deriv i hb)

theorem W_deriv (k : ℕ) (hb : 0 < b) : HasDerivAt (W k) (-(R k b)) b := by
  rw [R, ← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (fun i _ => w_deriv i hb)

theorem reg (hk : 0 < k) (hb : 0 < b) : Regular (truncation k).Z b := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact (truncation k).regular hb

theorem q_trunc (i : Fin k) (b : ℝ) : (truncation k).q b i = q i.val b :=
  (q_eq i.val b).symm

theorem potential_d (k : ℕ) (hb : 0 < b) :
    HasD2 (potential (truncation k).Z) b (-V k b) (W k b) := by
  rw [V, W, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  have e := (truncation k).finite_jet hb
  simp_rw [q_trunc] at e
  simp_rw [fun i => v_eq i hb, fun i => w_eq i hb]
  exact e

theorem mass_product (k : ℕ) (hb : 0 < b) :
    mass k b = ∏ i ∈ Finset.range k, bias (q i b) := by
  rw [mass, (truncation k).mass_product hb, ← Fin.prod_univ_eq_prod_range]
  simp_rw [q_trunc]

theorem mass_pos (hk : 0 < k) (hb : 0 < b) : 0 < mass k b := (reg hk hb).mass_pos

theorem mass_lt (hk : 0 < k) (hb : 0 < b) : mass k b < 1 := (reg hk hb).lt

theorem mass_anti (hm : 0 < m) (hb : 0 < b) (h : m ≤ k) : mass k b ≤ mass m b := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [mass_product _ hb, Finset.prod_range_succ, ← mass_product _ hb]
    exact (mul_le_of_le_one_right (mass_pos (hm.trans_le h) hb).le
      (bias_mem (q_pos k b) (q_lt k hb)).2.le).trans ih

theorem mass_mono (hk : 0 < k) (ha : 0 < a) (hab : a ≤ b) : mass k a ≤ mass k b := by
  let _ : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact (truncation k).mass_strict.monotoneOn ha (ha.trans_le hab) hab

theorem mass_deriv (hk : 0 < k) (hb : 0 < b) : HasDerivAt (mass k) (mass k b * V k b) b := by
  have h := (mass_jet_of_potential (reg hk hb) (potential_d k hb)).first
  rw [neg_neg] at h
  exact h

theorem sign (hk : 0 < k) (hb : 0 < b) (s : Statistics) :
    SignType.sign (deltaC (sectors (truncation k).Z s) b) = SignType.sign (score k b) :=
  sign_indicator (reg hk hb) hb (potential_d k hb) s

theorem score_deriv (hk : 0 < k) (hb : 0 < b) :
    HasDerivAt (score k) (2 * mass k b ^ 2 * V k b * (V k b ^ 2 + W k b) -
      2 * (1 + mass k b ^ 2) * V k b * W k b + (1 - mass k b ^ 2) * R k b) b := by
  have m₁ := (mass_deriv hk hb).pow 2
  have d := (hasDerivAt_const b (1:ℝ))
  have e := ((d.fun_add m₁).fun_mul ((V_deriv k hb).pow 2)).fun_sub
    ((d.fun_sub m₁).fun_mul (W_deriv k hb))
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at e
  convert! e using 1
  ring

private theorem score_deriv_neg {m v w r : ℝ} (hp : 0 < v) (hm : 0 < m) (ht : m < 1)
    (e : indicator m v w = 0) (h : v*r - w^2 < v^4) :
    2*m^2*v*(v^2+w) - 2*(1+m^2)*v*w + (1-m^2)*r < 0 := by
  have h₁ := sub_pos.mpr (pow_lt_one₀ hm.le ht (show (2:ℕ) ≠ 0 by decide))
  have a := mul_neg_of_pos_of_neg h₁ (sub_neg.mpr h)
  apply neg_of_mul_neg_right _ hp.le
  unfold indicator at e
  linear_combination a + (v^2-w) * e

theorem negative_at_zero (hk : 0 < k) (hb : 0 < b) (h : safe k b) (e : score k b = 0) :
    deriv (score k) b < 0 := by
  rw [(score_deriv hk hb).deriv]
  exact score_deriv_neg (V_pos hk hb) (mass_pos hk hb) (mass_lt hk hb)
    e (h.resolve_right (not_lt.mpr e.ge))

theorem V_eq (k : ℕ) (hb : 0 < b) : V k b = (truncation k).oddPowers.moment 1 b :=
  neg_injective ((potential_d k hb).first.unique ((truncation k).potential_jet hb).first)

theorem W_eq (k : ℕ) (hb : 0 < b) : W k b = (truncation k).oddPowers.moment 2 b :=
  (potential_d k hb).second.unique ((truncation k).potential_jet hb).second

theorem R_eq (k : ℕ) (hb : 0 < b) : R k b = (truncation k).oddPowers.moment 3 b := by
  have h : W k =ᶠ[𝓝 b] (truncation k).oddPowers.moment 2 :=
    (lt_mem_nhds hb).mono fun _ h => W_eq k h
  exact neg_injective <| (W_deriv k hb).unique
    (((truncation k).oddPowers.deriv_moment 2 hb).congr_of_eventuallyEq h)

theorem V_anti (k : ℕ) (ha : 0 < a) (hab : a ≤ b) : V k b ≤ V k a := by
  rw [V_eq k (ha.trans_le hab), V_eq k ha]
  exact (truncation k).oddPowers.anti 1 ha (ha.trans_le hab) hab

theorem W_anti (k : ℕ) (ha : 0 < a) (hab : a ≤ b) : W k b ≤ W k a := by
  rw [W_eq k (ha.trans_le hab), W_eq k ha]
  exact (truncation k).oddPowers.anti 2 ha (ha.trans_le hab) hab

end PrimonParity.Prefix
