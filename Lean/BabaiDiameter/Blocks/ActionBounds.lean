import BabaiDiameter.Blocks.Domain

/-! Rounding thresholds for uniqueness, composition and equality of block dimensions. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}
  {m n l : ℕ} {x y z : G}
open scoped commutatorElement
variable {L : Subgroup G} {d : G → I → ℂ} {i j : I} {k : ℕ}

namespace Chart
variable (h : Chart V s Y M)
include h

theorem strict {n : ℕ} (p : 0 < n) : tiny Y n < 1 := by
  apply (tiny_one h.one p).trans_lt
  rw [div_lt_iff₀ h.Ypos]
  linarith only [h.large]

theorem small_square {n : ℕ} (le : 2 ≤ n) :
    (Fintype.card I:ℝ)^2 * tiny Y n ^ 2 < 1 := by
  rw [tiny_sq]
  have t := pow_le_pow_left₀ (Nat.cast_nonneg _) h.size 2
  exact (absorb_pow h.one t (by omega : 1+2 ≤ n+n)).trans_lt (h.strict (by decide))

theorem small {n : ℕ} (le : 2 ≤ n) :
    (Fintype.card I:ℝ) * tiny Y n ^ 2 < 1 := by
  rw [tiny_sq]
  exact (absorb h.one h.size (by omega : 1 < n+n)).trans_lt (h.strict (by decide))

theorem limit : (Fintype.card I:ℝ)*tiny Y 90 + tiny Y 1000 ≤ tiny Y 85 :=
  Diagonal.budget h.one h.two (absorb h.one h.size (by decide)) (tiny_le h.one (by decide))

end Chart

end BabaiDiameter.Blocks
