import BabaiDiameter.Classes.Positive
import BabaiDiameter.Foundations.Conjugates

/-! A sparse set of conjugates suffices to witness noncommutation after every rotation. -/
set_option autoImplicit false
namespace BabaiDiameter.Classes
open Matrix Finset Moments UnitaryRep Width
open scoped commutatorElement ComplexConjugate
open Real (log log_nonneg log_mul log_pow log_le_log log_lt_log log_le_sub_one_of_pos)
variable {G H P I : Type*} [Group G] [Group H] [Group P] [Fintype I] [DecidableEq I]
  {ρ : UnitaryRep G I} {x y z : G} {X s : ℝ} {A B : Matrix I I ℂ}

open Subgroup
variable [Fintype G] [IsSimpleGroup G]

theorem generating (size : log (Nat.card G) ≤ X) (n : x ≠ 1) :
    ∃ F : Finset G, (F.card:ℝ) ≤ 2*X ∧ closure (F : Set G) = ⊤ ∧
      ∀ y ∈ F, ∃ g, g*x*g⁻¹ = y := by
  classical
  let T := univ.image (fun g : G => g*x*g⁻¹)
  have top : normalClosure ({x} : Set G) = ⊤ := by
    apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left
    intro h
    have a : x ∈ normalClosure ({x} : Set G) := subset_normalClosure rfl
    rw [h] at a
    exact n (mem_bot.mp a)
  have gen : closure (T : Set G) = ⊤ := by
    have b : closure ((univ : Finset G) : Set G) = ⊤ := by rw [coe_univ,Subgroup.closure_univ]
    apply top_unique
    rw [← top,← short_normal_generation b {x} size]
    apply Subgroup.closure_mono
    rintro _ ⟨g,_,z,e,rfl⟩
    rw [Set.mem_singleton_iff.mp e]
    exact mem_image.mpr ⟨g,mem_univ _,rfl⟩
  obtain ⟨F,a,b,c⟩ := sparse_cover size T
  have p := (Layers.card_log G).trans size
  refine ⟨F,b,closure_of_cover (by positivity) c gen,fun y m => ?_⟩
  obtain ⟨g,_,e⟩ := mem_image.mp (a m)
  exact ⟨g,e⟩

omit [Fintype G] in
theorem noncommuting (na : ¬ IsMulCommutative G) (n : x ≠ 1) {F : Finset G}
    (gen : closure (F : Set G) = ⊤) (g : G) : ∃ y ∈ F, ⁅x,g*y*g⁻¹⁆ ≠ 1 := by
  by_contra! bad
  have p : x ∈ centralizer ((MulAut.conj g).toMonoidHom '' (F : Set G)) := by
    apply mem_centralizer_iff_commutator_eq_one'.mpr
    rintro _ ⟨y,m,rfl⟩
    exact bad _ m
  rw [← centralizer_closure,← MonoidHom.map_closure (MulAut.conj g).toMonoidHom,
    gen,Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective,coe_top,centralizer_univ,
    Sections.centerless na] at p
  exact n (mem_bot.mp p)

end BabaiDiameter.Classes
