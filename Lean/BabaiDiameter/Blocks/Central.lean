import BabaiDiameter.Blocks.Witness

/-! Every block-fixing element centralizes every short element of the abelian subgroup. -/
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

theorem Chart.detect (h : Chart V s Y M) (hx : Within V s Y 300 x)
    (p : (M x - 1).frobeniusNorm^2 ≤ tiny Y 1) : x = 1 := by
  by_contra ne
  have low := h.sep x hx ne 1 norm_one
  rw [one_smul] at low
  have high := (tiny_one h.one (by decide : 0 < 1)).trans
    (one_div_le_one_div_of_le (by norm_num) h.large)
  have le := pow_le_pow_left₀ (by norm_num) (low.trans (opNorm_le_frobeniusNorm _)) 2
  linarith only [le,p,high]

theorem Action.centralizes (a : Action V s Y L M e π)
    (hy : Within V s Y 90 y) (f : π y = 1) (l : x ∈ L) (hx : Within V s Y 110 x) :
    y*x = x*y := by
  have h := a.toChart
  have d := a.displacement hy (h.mono hx (by decide)) (a.scalar _ l hx)
  rw [f] at d
  simp only [weight,Equiv.Perm.one_apply,ne_eq,not_true_eq_false,ite_false,
    Finset.sum_const_zero,mul_zero,zero_add] at d
  exact commutatorElement_eq_one_iff_mul_comm.mp
    (h.detect (h.bracket hy hx (by decide) (by decide)) (d.trans (tiny_le h.one (by decide))))

end BabaiDiameter.Blocks
