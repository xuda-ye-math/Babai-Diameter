import BabaiDiameter.LogLog.PackingTableWindow
import BabaiDiameter.LogLog.PackingConj
import BabaiDiameter.LogLog.PackingArray
import BabaiDiameter.LogLog.PackingFinish

/-! Count conjugate, commutator and scalar records with a common scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real
open scoped ComplexOrder MatrixOrder Classical commutatorElement

namespace Tables

variable {s : Scales} (b : Rates s) {G I : Type} [Group G] [Fintype G]
    [Fintype I] [DecidableEq I] (V : BallSystem G)
    (sol : Layers.term (⊤ : Subgroup G) (depth s) = ⊥)
    (chain : ShortChains (V.sets (10*b.r):Set G) s.count)
    (U : G →* Matrix I I ℂ) (uni : ∀ g, U g ∈ unitaryGroup I ℂ)
    {d δ : ℝ} (dp : 1 ≤ d) (size : log (4*d) ≤ 10*s.W)
    (lo : 1/s.W^2 ≤ δ) (hi : δ ≤ 1)

include sol chain uni dp size lo hi

theorem estimate (ρ : Matrix I I ℂ) (st : Quantum.State ρ)
    (rank : (ρ.rank:ℝ) ≤ 2*d)
    (move : ∀ x ∈ V.sets b.T, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/b.T)
    (tv : ∀ x ∈ V.sets b.T, (U x*ρ*(U x)ᴴ-ρ).traceNorm ≤ 1/b.T)
    (sep : ∀ x ∈ V.sets b.T, x ≠ 1 → δ/3 ≤ ((U x-1)*CFC.sqrt ρ).frobeniusNorm)
    (Y : Finset G) (ne : Y.Nonempty) (sub : Y ⊆ V.sets 2)
    (pair : ∀ x ∈ Y, ∀ y ∈ Y, x⁻¹*y ∈ V.sets 2) :
    log (Y.card:ℝ) ≤ 5*(10^30*d*(1+log (1/δ))) := by
  have pos := zero_lt_one.trans_le dp
  have δp : 0 < δ := (one_div_pos.mpr (pow_pos s.Wp _)).trans_le lo
  have l := log_nonneg ((le_div_iff₀ δp).mpr (by simpa using hi) : 1 ≤ 1/δ)
  have cap : 10^30*d ≤ 10^30*d*(1+log (1/δ)) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right l)
  have cheap : 10^20*d ≤ 10^30*d :=
    mul_le_mul_of_nonneg_right (by norm_num) pos.le
  have sz := size.trans b.size
  refine finish V sol b.lo b.ladder b.len chain ?_ ?_ ?_ Y ne sub pair
  · intro A one few len comm
    refine le_trans ?_ cap
    exact conjugates V U uni ρ st sol b.big dp sz b.kb b.dep b.huge b.room rank move tv
      (fun x hx nx => (b.test_gap lo).trans (sep x hx nx)) A one (b.relax few) len
      (by linarith only [b.rp]) b.fit
      (fun g hg h hh => comm g (V.mono b.outer hg) h (V.mono b.outer hh))
  · intro A B _ _ ac bc E en es x z f xm zm shape central
    exact (arrays V U uni ρ st b.big dp sz b.spectral rank move (b.gap_le lo) hi sep
      b.rp b.fit' (b.relax ac) (b.relax bc) E en es x z f xm zm shape central).trans
        (cheap.trans cap)
  intro E en es comm
  exact (single V U uni ρ st b.big dp sz b.spectral rank move (b.gap_le lo) hi sep
    E en es comm).trans (mul_le_mul_of_nonneg_right cheap (by positivity))

end Tables
end BabaiDiameter.LogLog.Packing
