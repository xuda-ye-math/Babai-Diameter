import BabaiDiameter.LogLog.DepthMeter

/-! An invariant distribution gives a diagonal weight commuting with
the permutation action. Moved points are detected on the diagonal. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Matrix Real Finset

private theorem perm_entry {I : Type} [Fintype I] [DecidableEq I]
    (p : Equiv.Perm I) (i j : I) :
    (permMatrixHom p : Matrix I I ℂ) i j = if i = p j then 1 else 0 := by
  rw [permMatrixHom_apply,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply]
  simp only [Option.mem_some_iff,Equiv.Perm.inv_eq_iff_eq]

theorem weighted {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    (p : G →* Equiv.Perm I) (w : I → ℝ) (nn : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (inv : ∀ g i, w (p g i) = w i) :
    ∃ a : Meter G, a.dim = Fintype.card I ∧
      ∀ g, (∑ i, if p g i = i then 0 else w i) ≤ a.cost g := by
  let U : UnitaryAction G I := ⟨permMatrixHom.comp p,by
    intro g
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose,MonoidHom.comp_apply,
      permMatrixHom_apply,conjTranspose_permMatrix,← permMatrix_mul,
      mul_inv_cancel,permMatrix_one]⟩
  let B := diagonal fun i => (√(w i) : ℂ)
  have entry (g : G) (i j : I) : U.rep g i j = if i = p g j then 1 else 0 :=
    perm_entry (p g) i j
  have norm : B.frobeniusNorm^2 = 1 := by
    unfold B
    rw [frobeniusNorm_sq,← mass]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · rw [diagonal_apply_eq,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sqrt_nonneg _),sq_sqrt (nn _)]
    · intro j _ h
      rw [diagonal_apply_ne _ h.symm]
      norm_num
    · simp
  have fixed (g : G) : B * U.rep g = U.rep g * B := by
    ext i j
    rw [diagonal_mul,mul_diagonal,entry]
    split
    · next e => rw [mul_one,one_mul,e,inv]
    · rw [mul_zero,zero_mul]
  refine ⟨⟨I,U,B,norm,fixed⟩,rfl,fun g => ?_⟩
  change _ ≤ ((U.rep g - 1) * B).frobeniusNorm^2
  rw [frobeniusNorm_sq]
  apply sum_le_sum
  intro i _
  apply le_trans _ (single_le_sum (f := fun j => ‖((U.rep g - 1) * B) i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i))
  split
  · exact sq_nonneg _
  · next ne =>
    rw [mul_diagonal,Matrix.sub_apply,entry,ite_eq_right (Ne.symm ne),one_apply_eq,
      zero_sub,neg_one_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _),sq_sqrt (nn _)]

end BabaiDiameter.LogLog.Depth
