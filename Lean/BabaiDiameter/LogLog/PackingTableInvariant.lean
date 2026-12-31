import BabaiDiameter.LogLog.PackingTableEstimate

/-! Smoothing on the soluble subgroup preserves the separation used by all records. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Tables

theorem inverse_power {t u : ℝ} (n : ℕ) (p : 0 < t) (le : t^n ≤ u) : 1/u ≤ 1/t^n :=
  one_div_le_one_div_of_le (pow_pos p n) le

variable {s : Scales} (b : Rates s) {G I : Type} [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] (V : BallSystem G)
    (sol : Layers.term (⊤ : Subgroup G) (depth s) = ⊥)
    (chain : ShortChains (V.sets (10*b.r):Set G) s.count)
    (U : G →* Matrix I I ℂ) (uni : ∀ g, U g ∈ unitaryGroup I ℂ)
    {d δ : ℝ} (dp : 1 ≤ d) (size : log (4*d) ≤ 10*s.W)
    (lo : 1/s.W^2 ≤ δ) (hi : δ ≤ 1)

include sol chain uni dp size lo hi

theorem count (E σ : Matrix I I ℂ) (proj : IsStarProjection E)
    (state : Quantum.State σ) (supp : E*σ=σ) (rank : (E.rank:ℝ) ≤ d)
    (leak : ∀ z ∈ V.sets (b.T^100),
      ((1-E)*U z*CFC.sqrt σ).frobeniusNorm ≤ 1/(s.R:ℝ))
    (sep : ∀ z ∈ V.sets (b.T^100), z ≠ 1 → δ ≤ ((U z-1)*CFC.sqrt σ).frobeniusNorm)
    (Y : Finset G) (ne : Y.Nonempty) (sub : Y ⊆ V.sets 2)
    (pair : ∀ x ∈ Y, ∀ y ∈ Y, x⁻¹*y ∈ V.sets 2) :
    log (Y.card:ℝ) ≤ 5*(10^30*d*(1+log (1/δ))) := by
  have p : 0 < b.T := by linarith only [b.top]
  have loss := inverse_power 100 p b.cost
  have e := (one_div_le_one_div_of_le (pow_pos b.kp 2) b.sub).trans (b.gap_le lo)
  obtain ⟨J,jf,jd,A,ρ,unit,st,rr,mv,tv,se⟩ :=
    Quantum.invariant V U uni E σ proj state supp rank dp b.top (size.trans b.small)
      e hi (fun z hz => (leak z hz).trans loss) sep
  exact estimate b V sol chain A unit dp size lo hi ρ st rr mv tv se Y ne sub pair

omit sol chain uni size in
theorem account {u v h : ℝ} (mass : u ≤ 2*v+h)
    (bound : v ≤ 5*(10^30*d*(1+log (1/δ)))) :
    u ≤ 10^40*d*(1+log (1/δ)) + h := by
  have δp : 0 < δ := (one_div_pos.mpr (pow_pos s.Wp _)).trans_le lo
  have l := log_nonneg ((le_div_iff₀ δp).mpr (by simpa using hi) : 1 ≤ 1/δ)
  have p : 0 ≤ d := zero_le_one.trans dp
  have e : 0 ≤ d*(1+log (1/δ)) := by positivity
  linarith only [mass,bound,e]

end Tables
end BabaiDiameter.LogLog.Packing
