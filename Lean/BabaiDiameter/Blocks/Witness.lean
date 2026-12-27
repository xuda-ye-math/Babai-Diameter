import BabaiDiameter.Blocks.Measured

/-! A short nonidentity commutator supported, up to a small error, on the moved blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}
variable {π : G → Equiv.Perm J}

namespace Action
variable (a : Action V s Y L M e π)
include a

theorem displacement (hy : Within V s Y 90 y) (hx : Within V s Y 112 x)
    (cx : Cellwise e (M x) (tiny Y 180)) :
    (M ⁅y,x⁆ - 1).frobeniusNorm^2 ≤ 4*weight e (fun b => π y b ≠ b) + tiny Y 20 := by
  have h := a.toChart
  obtain ⟨w,v,t⟩ := cx
  have u := h.unit (h.mul hx hy (l:=114) (by decide) (by decide)) (by decide)
  have q := h.unit (h.bracket hy hx (l:=114) (by decide) (by decide)) (by decide)
  rw [← frobeniusNorm_mul_coisometry _ (show M (x*y)*(M (x*y))ᴴ = 1 from u.2),
    Matrix.sub_mul,Matrix.one_mul]
  apply localized h (mul_mem q u) u
  intro i j f
  have c := (norm_apply_le_opNorm _ i j).trans (h.measurement hy hx t)
  rw [Matrix.sub_apply] at c
  have p := fixed_entry (a.pattern y hy) v (positive h.one 90).le j (not_not.mp f) i
  exact (norm_le_norm_sub_add _ _).trans
    (Diagonal.budget h.one h.two (c.trans (tiny_le h.one (by decide)))
      (p.trans (absorb h.one h.two (by decide))))

theorem witness (hy : Within V s Y 90 y) (ne : π y ≠ 1) :
    ∃ x ∈ L, Within V s Y 112 x ∧ ⁅y,x⁆ ≠ 1 ∧ Within V s Y 120 ⁅y,x⁆ ∧
      (M ⁅y,x⁆ - 1).frobeniusNorm^2 ≤ 4*weight e (fun b => π y b ≠ b) + tiny Y 20 := by
  have b := mt (a.fixed y hy) ne
  push Not at b
  obtain ⟨x,l,hx,c,t⟩ := b
  exact ⟨x,l,hx,fun he => t (commutatorElement_eq_one_iff_mul_comm.mp he).symm,
    a.toChart.bracket hy hx (by decide) (by decide),a.displacement hy hx c⟩

end Action

end BabaiDiameter.Blocks
