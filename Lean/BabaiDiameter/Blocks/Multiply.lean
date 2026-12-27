import BabaiDiameter.Blocks.Pattern

/-! Multiplicativity and uniqueness of block permutations from entrywise bounds. -/
set_option autoImplicit false
namespace BabaiDiameter.Blocks
open Matrix Diagonal
variable {I J G : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Y s : ℝ} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {e : I → J} {σ ρ : Equiv.Perm J} {A B C : Matrix I I ℂ} {τ δ : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem Follows.mono (p : Follows e σ A τ) (h : τ ≤ δ) : Follows e σ A δ :=
  fun i j n => (p i j n).trans h

theorem Follows.unique (p : Follows e σ A τ) (q : Follows e ρ A τ)
    (onto : Function.Surjective e) (u : A ∈ unitaryGroup I ℂ)
    (small : (Fintype.card I:ℝ)*τ^2 < 1) : σ = ρ := by
  ext b
  obtain ⟨j,rfl⟩ := onto b
  obtain ⟨i,h⟩ := prominent (v:=fun i => A i j) small (unit_col u j)
  have l : e i = σ (e j) := by_contra fun ne => h.not_ge (p _ _ ne)
  have r : e i = ρ (e j) := by_contra fun ne => h.not_ge (q _ _ ne)
  exact l.symm.trans r

theorem Follows.mul (p : Follows e σ A τ) (q : Follows e ρ B τ)
    (u : A ∈ unitaryGroup I ℂ) (v : B ∈ unitaryGroup I ℂ) :
    Follows e (σ*ρ) (A*B) (Fintype.card I*τ) := by
  intro i j ne
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  have b (k : I) : ‖A i k*B k j‖ ≤ τ := by
    rw [norm_mul]
    by_cases s : e k = ρ (e j)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (unit_entry v _ _)).trans
        (p _ _ (by rw [s]; exact ne))
    · exact (mul_le_of_le_one_left (norm_nonneg _) (unit_entry u _ _)).trans (q _ _ s)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s:=Finset.univ) fun k _ => b k)

omit [DecidableEq I] in
theorem Follows.close (p : Follows e σ A τ) (near : (B-A).opNorm ≤ δ) :
    Follows e σ B (τ+δ) := by
  intro i j ne
  have t := (norm_apply_le_opNorm _ i j).trans near
  rw [Matrix.sub_apply] at t
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add t (p _ _ ne))

omit [Fintype I] [DecidableEq I] in
theorem Follows.adj (p : Follows e σ A τ) : Follows e σ⁻¹ Aᴴ τ := by
  intro i j ne
  rw [conjTranspose_apply,norm_star]
  exact p _ _ fun he => ne (by rw [he]; exact (σ.symm_apply_apply _).symm)

end BabaiDiameter.Blocks
