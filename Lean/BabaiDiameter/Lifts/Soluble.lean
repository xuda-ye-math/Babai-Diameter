import BabaiDiameter.Lifts.Quotient
import BabaiDiameter.Primitive.Permutations

/-! Small exact local images of soluble groups, including permutation actions. -/
set_option autoImplicit false
namespace BabaiDiameter.Lifts
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P L : Type*} [Group G] [Group H] [Group P] [Group L]

open Vtlean.NonVN
variable [Finite G] [Group.IsSolvable G] {S : Finset G} {X Y : ℝ}

theorem Exact.solvable [Finite L] {ψ : G → L}
    (e : Exact S (Y^40) ψ) (small : log (Nat.card G) ≤ X)
    (size : log (Nat.card L) ≤ Y^10) (large : 16 ≤ Y) (le : X ≤ Y)
    (cost : (4:ℝ)^Length.total X ≤ Y) :
    Group.IsSolvable (Subgroup.closure (ψ '' (S : Set G))) := by
  rw [← image]
  let q : G →* Unit := 1
  let p := q.comp (first S ψ)
  have life : Lift (wordBalls (letters S ψ)) 1 p :=
    fun _ => ⟨1,one_ball _ _,Subsingleton.elim _ _⟩
  have k := trivial (generated S ψ large (small.trans le) size) large cost life
    (projection q _ (Length.end_subgroup small q.ker)) e.locality
  have top : p.ker = ⊤ := top_unique fun _ _ => MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
  rw [top,Layers.top] at k
  have : Group.IsSolvable (graph S ψ) := ⟨_,k⟩
  exact Group.isSolvable_of_surjective (second S ψ).rangeRestrict_surjective

theorem Exact.permutation_count {Ω : Type*} [Finite Ω] [Nonempty Ω] {ψ : G → Equiv.Perm Ω}
    (e : Exact S (Y^40) ψ) (small : log (Nat.card G) ≤ X)
    (size : log (Nat.card (Equiv.Perm Ω)) ≤ Y^10) (large : 16 ≤ Y) (le : X ≤ Y)
    (cost : (4:ℝ)^Length.total X ≤ Y) :
    log (Nat.card (Subgroup.closure (ψ '' (S : Set G)))) ≤ 4*((Nat.card Ω:ℝ)-1) := by
  have := e.solvable small size large le cost
  exact Primitive.permutations _ Ω

end BabaiDiameter.Lifts
