import BabaiDiameter.Diagonal.Estimate

/-! Simultaneous diagonal approximation of a commuting set within a local model. -/
set_option autoImplicit false
namespace BabaiDiameter.Diagonal
open Matrix
open scoped ComplexConjugate
variable {I J K α : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {a b D τ ε : ℝ}

variable {G : Type*} [Group G] {Ω : Finset G} {M : G → Matrix I I ℂ} {Y : ℝ}

theorem commuting (big : 10 ≤ Y) (size : (Fintype.card I:ℝ) ≤ Y)
    (p : LocalModel Ω (tiny Y 1000) M)
    (A : Set G) (sub : ∀ x ∈ A, x ∈ Ω)
    (closed : ∀ x ∈ A, ∀ y ∈ A, x*y ∈ Ω) (comm : ∀ x ∈ A, ∀ y ∈ A, x*y=y*x) :
    ∃ U ∈ unitaryGroup I ℂ, ∃ d : G → I → ℂ,
      (∀ x i, ‖d x i‖ = 1) ∧ ∀ x ∈ A, (coord U (M x) - diagonal (d x)).opNorm ≤ tiny Y 340 := by
  classical
  have ne := p.dimension
  have h : Family (fun x : A => M x) (2*tiny Y 1000) := by
    refine ⟨fun x => p.unitary _ (sub _ x.2),fun x y => ?_⟩
    have f (x y : A) := p.approx _ (sub _ x.2) _ (sub _ y.2) (closed _ x.2 _ y.2)
    have a := f x y
    rw [comm _ x.2 _ y.2,opNorm_sub_comm] at a
    rw [two_mul]
    exact (opNorm_sub_le_add_sub _ _ _).trans (add_le_add a (f y x))
  obtain ⟨U,u,d,t,s⟩ := estimate big size h
  refine ⟨U,u,fun x => if r : x ∈ A then d ⟨x,r⟩ else fun _ => 1,?_,?_⟩
  · intro x i
    dsimp only
    split
    · exact t _ _
    · exact norm_one
  · intro x hx
    simp only [dite_eq_left hx]
    exact s ⟨x,hx⟩

end BabaiDiameter.Diagonal
