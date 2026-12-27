import BabaiDiameter.Blocks.Central

/-! Compression to a single fiber of the block map and control of the off-diagonal entries. -/
set_option autoImplicit false
namespace BabaiDiameter.Phases
open Matrix Diagonal Blocks
open scoped ComplexConjugate commutatorElement
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s δ ε : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {L : Subgroup G} {π : G → Equiv.Perm J}
  {A B U : Matrix I I ℂ} {x y z : G} {a b : ℂ} {n : ℕ}
variable [DecidableEq J] {j : J}

def corner (e : I → J) (j : J) (A : Matrix I I ℂ) : Matrix (Fiber e j) (Fiber e j) ℂ :=
  A.submatrix Subtype.val Subtype.val

noncomputable def part (e : I → J) (j : J) (A : Matrix I I ℂ) := polarUnitary (corner e j A)

theorem part_unit (e : I → J) (j : J) (A : Matrix I I ℂ) :
    part e j A ∈ unitaryGroup (Fiber e j) ℂ := polar_unitary _

omit [DecidableEq I] in
theorem corner_bound (e : I → J) (j : J) (A B : Matrix I I ℂ) :
    (corner e j A - corner e j B).opNorm ≤ (A-B).opNorm :=
  opNorm_submatrix_le (A-B) Subtype.val_injective Subtype.val_injective

omit [Fintype I] [DecidableEq J] in
theorem entry {w : J → ℂ} (j : J) (i k : Fiber e j) :
    diagonal (w ∘ e) i.val k.val = if i = k then w j else 0 := by
  by_cases h : i = k
  · subst k
    rw [diagonal_apply_eq,Function.comp_apply,i.property,ite_eq_left rfl]
  · rw [diagonal_apply_ne _ (fun t => h (Subtype.ext t)),ite_eq_right h]

omit [Fintype I] [DecidableEq J] in
theorem project_scalar {w : J → ℂ} (j : J) :
    corner e j (diagonal (w ∘ e)) = w j • (1 : Matrix (Fiber e j) (Fiber e j) ℂ) := by
  rw [smul_one_eq_diagonal]
  ext i k
  rw [diagonal_apply]
  exact entry j i k

abbrev orderAt (e : I → J) (j : J) := Equiv.sumCompl (fun i => e i = j)

omit [DecidableEq I] in
theorem small_cross (j : J) (p : Follows e 1 A δ) (nn : 0 ≤ δ) :
    Off (fun _ : Unit => A.submatrix (orderAt e j) (orderAt e j)) (Fintype.card I*δ) := by
  intro _
  have c := Fintype.card_congr (orderAt e j)
  rw [← c]
  apply square_bound nn
  intro i k
  cases i <;> cases k
  · simpa only [Matrix.sub_apply,join,fromBlocks_apply₁₁,toBlocks₁₁,of_apply,sub_self,norm_zero]
      using nn
  · rename_i l r
    simp only [Matrix.sub_apply,join,fromBlocks_apply₁₂,Matrix.zero_apply,sub_zero]
    exact p l r fun t => r.property (t.symm.trans l.property)
  · rename_i r l
    simp only [Matrix.sub_apply,join,fromBlocks_apply₂₁,Matrix.zero_apply,sub_zero]
    exact p r l fun t => r.property (t.trans l.property)
  · simpa only [Matrix.sub_apply,join,fromBlocks_apply₂₂,toBlocks₂₂,of_apply,sub_self,norm_zero]
      using nn

end BabaiDiameter.Phases
