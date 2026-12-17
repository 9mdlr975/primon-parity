import PrimonParity.Divergence
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The rational primon gas

We identify its real Euler product with Mathlib's complex Riemann zeta
function on the half-line of absolute convergence. The pole and the
Basel evaluation are then imported as exact theorems.
-/

noncomputable section
open Real Filter Topology
namespace PrimonParity

def rationalPrimes : PrimeSystem Nat.Primes 1 where
  norm p := p.val
  gt_one p := by exact_mod_cast p.property.one_lt
  nonneg := zero_le_one
  summable := by
    intro b hb
    exact (Real.summable_nat_rpow.mpr (neg_lt_neg hb)).subtype Nat.Prime

/-- The real, unprojected bosonic partition for the rational primes. -/
def zeta : ℝ → ℝ := rationalPrimes.Z

theorem zeta_complex {b : ℝ} (hb : 1 < b) : (zeta b : ℂ) = riemannZeta b := by
  have h := (rationalPrimes.boson_product hb).map Complex.ofRealHom Complex.continuous_ofReal
  have r := riemannZeta_eulerProduct_hasProd (s := (b : ℂ)) hb
  refine HasProd.unique h (r.congr_fun ?_)
  intro i
  change (((1 - (i.val : ℝ)^(-b))⁻¹ : ℝ) : ℂ) = _
  rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.ofReal_natCast]

theorem zeta_series {b : ℝ} (hb : 1 < b) :
    zeta b = ∑' n : ℕ, 1 / (n : ℝ)^b := by
  apply Complex.ofReal_injective
  rw [zeta_complex hb, zeta_eq_tsum_one_div_nat_cpow (s := (b : ℂ)) hb]
  simp only [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast]

theorem zeta_pole : SimplePole zeta 1 1 := by
  apply tendsto_sub_mul_tsum_nat_rpow.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [zeta_series hx]

theorem zeta_two : zeta 2 = π^2 / 6 := by
  apply Complex.ofReal_injective
  rw [zeta_complex (by norm_num), Complex.ofReal_ofNat, riemannZeta_two]
  push_cast
  rfl

theorem zeta_critical : Critical zeta 1 1 :=
  ⟨zero_lt_one, zero_lt_one, fun _ => rationalPrimes.positive, rationalPrimes.shape, zeta_pole⟩

theorem zeta_regular {b : ℝ} (hb : 1 < b) : Regular zeta b := rationalPrimes.regular hb

theorem zeta_potential {b : ℝ} (hb : 1 < b) :
    potential zeta b = 2 * ∑' p : Nat.Primes, artanh ((p.val : ℝ) ^ (-b)) :=
  rationalPrimes.artanh_sum hb

theorem zeta_surplus_beta (a : Statistics) :
    Tendsto (deltaC (sectors zeta a)) (𝓝[>] 1) (𝓝 (4 * zeta 2)) := by
  simpa using zeta_critical.surplus a

theorem temp_inv {T : ℝ} (ht : T ∈ Set.Ioo (0:ℝ) 1) : 1 < T⁻¹ :=
  (one_lt_inv₀ ht.1).mpr ht.2

theorem temp_tendsto : Tendsto (fun T : ℝ => T⁻¹) (𝓝[<] 1) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ))
      (hasDerivAt_inv (one_ne_zero : (1:ℝ) ≠ 0)).continuousAt.tendsto)
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with T hT using temp_inv hT

/-- Exact Basel surplus in temperature, with Boltzmann constant one. -/
theorem basel_surplus (a : Statistics) :
    Tendsto (atTemp (deltaC (sectors zeta a))) (𝓝[<] 1) (𝓝 (2 * π^2 / 3)) := by
  rw [show 2 * π^2 / 3 = 4 * zeta 2 by rw [zeta_two]; ring]
  exact (zeta_surplus_beta a).comp temp_tendsto

theorem Leading.temperature {Z : ℝ → ℝ} (h : Leading Z 1 1) :
    Tendsto (fun T => (1-T)^2 * atTemp (capacity Z) T) (𝓝[<] 1) (𝓝 1) := by
  have t : Tendsto (fun T => T) (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have D := (t.pow 2).mul (h.heat.comp temp_tendsto)
  norm_num at D
  apply D.congr'
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with T hT
  have ht : 0 < T := hT.1
  simp only [atTemp]
  field_simp

/-- The leading coefficient is one for each of the four capacities. -/
theorem zeta_divergence (a : Statistics) :
    Tendsto (fun T => (1-T)^2 * atTemp (capacity (sectors zeta a).plus) T)
      (𝓝[<] 1) (𝓝 1) ∧
    Tendsto (fun T => (1-T)^2 * atTemp (capacity (sectors zeta a).minus) T)
      (𝓝[<] 1) (𝓝 1) :=
  ⟨(zeta_critical.sectors_leading a).1.temperature,
    (zeta_critical.sectors_leading a).2.temperature⟩

end PrimonParity
