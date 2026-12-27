import BabaiDiameter.Blocks.Dimension
import BabaiDiameter.Blocks.ActionBounds

/-! A displacement bound in terms of the total dimension of exceptional columns. -/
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

open Finset
open scoped Classical

noncomputable def weight (e : I → J) (P : J → Prop) : ℝ :=
  ∑ i, if P (e i) then 1 else 0

omit [DecidableEq I] in
theorem weight_sum [Fintype J] [DecidableEq J] (e : I → J) (P : J → Prop) :
    weight e P = ∑ b, if P b then (dim e b:ℝ) else 0 := by
  rw [weight,← Fintype.sum_fiberwise e]
  apply sum_congr rfl
  intro b _
  have t (i : Fiber e b) : (if P (e i) then (1:ℝ) else 0) = if P b then 1 else 0 := by
    rw [i.property]
  simp_rw [t]
  split <;> simp [*,dim,Fiber]

theorem column_diff (u : A ∈ unitaryGroup I ℂ) (v : B ∈ unitaryGroup I ℂ) (j : I) :
    ∑ i, ‖(A-B) i j‖^2 ≤ 4 := by
  have h (i : I) : ‖(A-B) i j‖^2 ≤ 2*‖A i j‖^2 + 2*‖B i j‖^2 := by
    rw [Matrix.sub_apply]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    nlinarith only [sq_nonneg (‖A i j‖-‖B i j‖)]
  apply (sum_le_sum (s:=univ) fun i _ => h i).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum,unit_col u,unit_col v]
  norm_num

theorem localized (h : Chart V s Y M) (u : A ∈ unitaryGroup I ℂ) (v : B ∈ unitaryGroup I ℂ)
    (P : J → Prop) (small : ∀ i j, ¬ P (e j) → ‖(A-B) i j‖ ≤ tiny Y 50) :
    (A-B).frobeniusNorm^2 ≤ 4*weight e P + tiny Y 20 := by
  let t := tiny Y 50
  have col (j : I) : ∑ i, ‖(A-B) i j‖^2 ≤
      4*(if P (e j) then (1:ℝ) else 0) + Fintype.card I*t^2 := by
    split
    · rw [mul_one]
      exact (column_diff u v j).trans (le_add_of_nonneg_right (by positivity))
    · rename_i k
      rw [mul_zero,zero_add]
      simpa only [sum_const,card_univ,nsmul_eq_mul,t] using
        (sum_le_sum (s:=univ) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (small i j k) 2)
  rw [frobeniusNorm_sq,sum_comm]
  apply (sum_le_sum (s:=univ) fun j _ => col j).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← sq]
  apply add_le_add le_rfl
  rw [show t = tiny Y 50 from rfl,tiny_sq]
  exact absorb_pow h.one (pow_le_pow_left₀ (Nat.cast_nonneg _) h.size 2) (by decide)

end BabaiDiameter.Blocks
