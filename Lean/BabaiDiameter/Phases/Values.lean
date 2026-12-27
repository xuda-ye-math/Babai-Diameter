import BabaiDiameter.Phases.RoundBlock

/-! A phase depends only on the group element represented by the commutator. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}
variable {χ : J → G → ℂˣ}

def Valid (V : BallSystem G) (s Y : ℝ) (L : Subgroup G) (π : G → Equiv.Perm J) (z : G) :=
  z ∈ L ∧ ∃ x y, Fixed V s Y π 80 x ∧ Fixed V s Y π 80 y ∧ ⁅x,y⁆ = z

omit [DecidableEq J] in
theorem Valid.short (h : Action V s Y L M e π) (q : Valid V s Y L π z) :
    Within V s Y 81 z := by
  obtain ⟨-,x,y,p,t,rfl⟩ := q
  exact h.toChart.bracket p.1 t.1 (by decide) (by decide)

noncomputable def value (χ : J → G → ℂˣ) (x : G) (j : J) := (χ j x : ℂ)

structure System (V : BallSystem G) (s Y : ℝ) (L : Subgroup G) (M : G → Matrix I I ℂ)
    (e : I → J) (π : G → Equiv.Perm J) (χ : J → G → ℂˣ) : Prop extends Action V s Y L M e π where
  root : ∀ x j, (value χ x j)^(dim e j) = 1
  close : ∀ x, Valid V s Y L π x → (M x - diagonal (value χ x ∘ e)).opNorm ≤ tiny Y 140

theorem values (h : Action V s Y L M e π) (z : G) :
    ∃ f : J → ℂˣ, (∀ j, (f j:ℂ)^(dim e j) = 1) ∧
      (Valid V s Y L π z → (M z - diagonal (fun i => (f (e i):ℂ))).opNorm ≤ tiny Y 140) := by
  by_cases ok : Valid V s Y L π z
  · obtain ⟨w,u,d⟩ := h.scalar z ok.1 (h.toChart.mono (ok.short h) (by decide))
    obtain ⟨-,x,y,p,q,rfl⟩ := ok
    choose r a b using round_block h p q u d
    have ne (j : J) : r j ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [Complex.norm_eq_one_of_pow_eq_one (a j) (dim_pos h.onto j).ne']; exact one_ne_zero)
    refine ⟨fun j => Units.mk0 (r j) (ne j),a,fun _ => ?_⟩
    apply (opNorm_sub_le_add_sub _ _ _).trans
    apply Diagonal.budget h.toChart.one h.toChart.two (d.trans (tiny_le h.toChart.one (by decide)))
    rw [opNorm_sub_comm,diagonal_sub]
    exact (opNorm_diagonal_le (positive h.toChart.one 150).le
      (fun i => b (e i))).trans (tiny_le h.toChart.one (by decide))
  exact ⟨fun _ => 1,fun _ => one_pow _,fun u => (ok u).elim⟩

theorem system (h : Action V s Y L M e π) :
    ∃ χ, System V s Y L M e π χ := by
  choose f t u using values h
  exact ⟨fun j x => f x j,h,t,u⟩

end BabaiDiameter.Phases
