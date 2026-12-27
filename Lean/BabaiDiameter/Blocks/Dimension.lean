import BabaiDiameter.Blocks.Multiply

/-! Block dimensions are preserved by rounding the sums of squared entry norms. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}

open Finset
variable [DecidableEq J]

abbrev Fiber (e : I → J) (b : J) := {i // e i = b}
noncomputable def dim (e : I → J) (b : J) := Fintype.card (Fiber e b)

omit [DecidableEq I] in
theorem dim_eq (b : J) : dim e b = (univ.filter fun i => e i = b).card :=
  Fintype.card_subtype _

omit [DecidableEq I] in
theorem dim_pos (onto : Function.Surjective e) (b : J) : 0 < dim e b := by
  obtain ⟨i,h⟩ := onto b
  exact Fintype.card_pos_iff.mpr ⟨i,h⟩

omit [DecidableEq I] in
theorem dim_le (b : J) : dim e b ≤ Fintype.card I :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

omit [DecidableEq I] in
theorem dim_sum [Fintype J] (e : I → J) : ∑ b, dim e b = Fintype.card I := by
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,dim] using
    Fintype.sum_fiberwise e (fun _ => (1:ℕ))

theorem Follows.dim_le (p : Follows e σ A τ) (u : A ∈ unitaryGroup I ℂ)
    (small : (Fintype.card I:ℝ)^2*τ^2 < 1) (b : J) : dim e b ≤ dim e (σ b) := by
  let S := univ.filter fun i => e i = b
  let T := univ.filter fun i => e i = σ b
  let a := fun i j => ‖A i j‖^2
  have left : ∑ i ∈ T, ∑ j ∈ S, a i j ≤ (T.card:ℝ) := by
    have h (i : I) (_ : i ∈ T) : ∑ j ∈ S, a i j ≤ 1 :=
      (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq (unit_row u i)
    simpa only [sum_const,nsmul_eq_mul,mul_one] using sum_le_sum h
  have right : ∑ i ∈ univ with ¬e i = σ b, ∑ j ∈ S, a i j < 1 := by
    apply lt_of_le_of_lt _ small
    rw [sq (Fintype.card I:ℝ),mul_assoc]
    have t (i : I) (hi : i ∈ univ.filter fun i => ¬e i = σ b) :
        ∑ j ∈ S, a i j ≤ (Fintype.card I:ℝ)*τ^2 := by
      have r (j : I) (hj : j ∈ S) : a i j ≤ τ^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (p i j (by rw [(mem_filter.mp hj).2]; exact (mem_filter.mp hi).2)) _
      exact (sum_le_sum r).trans ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans_eq
        (by rw [sum_const,card_univ,nsmul_eq_mul]))
    exact (sum_le_sum t).trans ((sum_le_univ_sum_of_nonneg fun _ => by positivity).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul]))
  have all : ∑ i, ∑ j ∈ S, a i j = (S.card:ℝ) := by
    rw [sum_comm]
    simp only [a,unit_col u,sum_const,nsmul_eq_mul,mul_one]
  rw [← sum_filter_add_sum_filter_not univ (fun i => e i = σ b)] at all
  have lt : (S.card:ℝ) < T.card + 1 := all.symm.trans_lt (add_lt_add_of_le_of_lt left right)
  have d : S.card < T.card+1 := by exact_mod_cast lt
  rw [dim_eq,dim_eq]
  exact Nat.le_of_lt_succ d

theorem Follows.dimension (p : Follows e σ A τ) (u : A ∈ unitaryGroup I ℂ)
    (small : (Fintype.card I:ℝ)^2*τ^2 < 1) (b : J) : dim e (σ b) = dim e b := by
  have a : Aᴴ ∈ unitaryGroup I ℂ := Unitary.star_mem u
  exact le_antisymm ((p.adj.dim_le a small (σ b)).trans_eq
    (congrArg (dim e) (σ.symm_apply_apply b))) (p.dim_le u small b)

end BabaiDiameter.Blocks
