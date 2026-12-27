import BabaiDiameter.Detection.Second

/-! Restricting a word action without enlarging the word radius. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch

theorem projected {H : Subgroup G} {A : Finset H} {x : H} (p : 0 ≤ Y) (hx : x ∈ ball A Y) :
    x.val ∈ ball (markImage H.subtype A) Y := by
  have t (z : H) (hz : z ∈ A) : H.subtype z ∈ ball (markImage H.subtype A) 1 :=
    subset_ball le_rfl ((mem_markImage _ _).mpr ⟨z,hz,rfl⟩)
  have m := transport H.subtype zero_le_one p t hx
  rw [one_mul] at m
  exact m

theorem exact_restrict {H : Subgroup G} {A : Finset H}
    (e : Lifts.Exact (markImage H.subtype A) Y ψ) :
    Lifts.Exact A Y (fun x => ψ x.val) :=
  ⟨e.radius,e.one,fun _ a _ b c => e.mul _ (projected (zero_le_one.trans e.radius) a)
    _ (projected (zero_le_one.trans e.radius) b) (projected (zero_le_one.trans e.radius) c)⟩

variable {H : Subgroup G} {A : Finset H}
variable {I J : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {e : I → J} {D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G} [DecidableEq J]

omit [DecidableEq J] in
theorem fixed_image (sub : ∀ x ∈ A, Fixed V s Y π 10 x.val) :
    ∀ x ∈ markImage H.subtype A, Fixed V s Y π 10 x := by
  intro x hx
  obtain ⟨y,m,rfl⟩ := (mem_markImage _ _).mp hx
  exact sub _ m

end BabaiDiameter.Detection
