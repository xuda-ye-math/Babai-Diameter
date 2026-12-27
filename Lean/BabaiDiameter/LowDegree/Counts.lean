import BabaiDiameter.LowDegree.Cover
import BabaiDiameter.CentralBounds.Counts

/-! Both centralizer estimates for groups with a bounded matrix cover, without a product theorem. -/
set_option autoImplicit false
namespace BabaiDiameter.LowDegree
open Module OrbitSize Submodule ClassSize
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
universe u
variable {G H K I : Type*} [Group G] [Group H] [Field K] [Fintype I] [DecidableEq I]
  {π : H →* G} {ρ : H →* Matrix I I K} {x z : G} {m r : ℕ}

open CentralBounds Matrix
variable {G : Type u} [Group G] [Fintype G] [IsSimpleGroup G] {S : Finset G} {v : G → ℝ}
  {k X C L : ℝ} {d b : ℕ} {M : G → Matrix (Fin d) (Fin d) ℂ}
  {N : G → Matrix (Fin m) (Fin m) ℂ}

theorem counts (degree : Expenses.DegreeBound.{u} C) (outer : Passes.OuterIndex.{u} b)
    (h : Critical k X S v) (p : TransferCost.Params.{u} C X L) (l : L^6 ≤ radiusScale k X)
    (short : ModelAt v k X (radiusScale k X^40) M)
    (long : ModelAt v k X (longRadius k X S) N)
    (a : Bounded G) (huge : 10^460 ≤ k)
    (dim : (d:ℝ)*(k*log X) ≤ 300001*log (S.card:ℝ)*allowance X) :
    Counts M v k X (log S.card) Motion.gapMargin (factor b C) := by
  obtain ⟨K,f,n,nz,σ,le,inj⟩ := a.linear h.nonabelian
  obtain ⟨fr,all⟩ := a.consequences h.nonabelian
  have small : (Fintype.card (Fin n):ℝ) ≤ X^4 := by
    rw [Fintype.card_fin]
    have t : (limit:ℝ) ≤ X := le_trans (by norm_num [limit] : (limit:ℝ) ≤ 10^20) h.regime.large
    exact (Nat.cast_le.mpr le).trans (by
      rw [Nat.cast_pow]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) t 2).trans
        (pow_le_pow_right₀ h.xpos (by decide)))
  have mv := h.matrix_movement σ inj small fr huge short dim
  have ce := first_estimate degree outer h p l short long mv
  exact ⟨mv.gap,Centralizers.sparse ce
      (disp_mono (pow_le_pow_right₀ h.radius_exceeds.le (by decide))) (fun x _ => all x),
    fun sm => Centralizers.sparse (second_estimate degree outer h p l short long sm)
      (Finset.Subset.refl _) (fun x _ => all x)⟩

end BabaiDiameter.LowDegree
