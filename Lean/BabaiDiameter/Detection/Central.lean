import BabaiDiameter.Sections.Degree
import BabaiDiameter.Blocks.Domain

/-! Passing from a corrected faithful representation of a cover to the simple group. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

variable {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {W : Subgroup G} [IsSimpleGroup P]

theorem central_kernel (na : ¬ IsMulCommutative P) (c : Sections.Cover V q ⊤ s W) :
    Function.Surjective (q.comp W.subtype) ∧
      (q.comp W.subtype).ker = Subgroup.center W := by
  have onto : Function.Surjective (q.comp W.subtype) := by
    rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,Subgroup.range_subtype,c.image]
  refine ⟨onto,le_antisymm c.central.restricted ?_⟩
  intro x hx
  apply MonoidHom.mem_ker.mpr
  apply Subgroup.mem_bot.mp
  rw [← Sections.centerless na]
  apply Subgroup.mem_center_iff.mpr
  intro y
  obtain ⟨z,rfl⟩ := onto y
  rw [← map_mul,← map_mul,Subgroup.mem_center_iff.mp hx z]

theorem central_degree [Finite G] (na : ¬ IsMulCommutative P) (h : Chart V s Y M)
    (c : Sections.Cover V q ⊤ (s*Y^26) W) : Sections.Degree P (2*Fintype.card I^2) := by
  obtain ⟨onto,ker⟩ := central_kernel na c
  obtain ⟨ρ,inj,_⟩ := h.faithful W (fun _ t => h.mono (c.short _ t) (by decide))
  have : Nonempty I := h.model.dimension
  exact (Sections.of_central _ onto ker (MonoidHom.ofClass ρ) inj).mono (by omega)

end BabaiDiameter.Detection
