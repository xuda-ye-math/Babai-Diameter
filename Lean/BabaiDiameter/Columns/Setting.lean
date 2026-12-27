import BabaiDiameter.Phases.Support

/-! Phase data attached to the center of a normal subgroup of class at most two. -/
set_option autoImplicit false
namespace BabaiDiameter.Columns
open Phases Blocks Subgroup
open scoped commutatorElement
variable {I J G H : Type*} [Group G] [Group H] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {x y z : G} {T R : Set G} {m n k : ℕ} {j : J}
variable [DecidableEq J]

def axis (D : Subgroup G) := D ⊓ centralizer (D : Set G)

instance axis_normal [D.Normal] : (axis D).Normal := by unfold axis; infer_instance

theorem axis_comm (p : x ∈ axis D) (q : y ∈ axis D) : x*y=y*x :=
  mem_centralizer_iff.mp q.2 _ p.1

structure Setting (V : BallSystem G) (s Y : ℝ) (D : Subgroup G)
    (M : G → Matrix I I ℂ) (e : I → J) (π : G → Equiv.Perm J) (χ : J → G → ℂˣ) : Prop
    extends Phases.System V s Y (axis D) M e π χ where
  two : Layers.Two D

universe u
omit [DecidableEq J] in
theorem setting {ι : Type u} [Fintype ι] [DecidableEq ι] {N : G → Matrix ι ι ℂ}
    (h : Chart V s Y N) (D : Subgroup G) [D.Normal] (two : Layers.Two D) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∃ J : Type u, ∃ _inst : DecidableEq J, ∃ e : ι → J,
      ∃ π : G → Equiv.Perm J, ∃ χ, Setting V s Y D (fun x => Diagonal.coord U (N x)) e π χ := by
  classical
  obtain ⟨U,v,J,e,π,a⟩ := h.partition (axis D) (fun _ p _ q => axis_comm p q)
  obtain ⟨χ,g⟩ := system a
  exact ⟨U,v,J,inferInstance,e,π,χ,g,two⟩

namespace Setting
variable (h : Setting V s Y D M e π χ)
include h

theorem chart : Chart V s Y M := h.toSystem.toAction.toChart

theorem fixedOn (p : x ∈ D) (q : Within V s Y n x) (l : n ≤ 80) :
    Fixed V s Y π 80 x :=
  ⟨h.chart.mono q l,h.toSystem.toAction.central (h.chart.mono q (l.trans (by decide)))
    (mem_centralizer_iff.mpr fun _ m => (mem_centralizer_iff.mp m.2 _ p).symm)⟩

theorem pair (p : x ∈ D) (q : Within V s Y n x) (r : y ∈ D) (t : Within V s Y m y)
    (l : n ≤ 80) (a : m ≤ 80) : Pair V s Y (axis D) π x y :=
  ⟨h.fixedOn p q l,h.fixedOn r t a,
    D.commutator_le_self (commutator_mem_commutator p r),h.two (commutator_mem_commutator p r)⟩

end Setting

end BabaiDiameter.Columns
