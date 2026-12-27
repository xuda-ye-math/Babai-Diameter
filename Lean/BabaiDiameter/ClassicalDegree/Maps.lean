import CFSG.LocalAnalysis.ComponentInitial.SymplecticTorusWeylMatrices

/-! Maps from the special linear group to the two projective groups. -/
set_option autoImplicit false
namespace BabaiDiameter.ClassicalDegree
open CFSG.Open Matrix CFSG.LocalAnalysis.ComponentInitial.SymplecticTorusWeyl
variable {K : Type} [Field K] {n : ℕ}

noncomputable def project {I : Type} [Fintype I] [DecidableEq I]
    (L : Subgroup (GL I K)) : L →* StatedProj L :=
  QuotientGroup.mk' ((StatedScalars I K).subgroupOf L)

theorem diagonal {I : Type} [Fintype I] [DecidableEq I] {L : Subgroup (GL I K)}
    {x : L} (h : project L x = 1) (i j : I) (ne : i ≠ j) : x.val.val i j = 0 := by
  obtain ⟨u,eu⟩ := (QuotientGroup.eq_one_iff x).mp h
  change GeneralLinearGroup.scalar I u = x.val at eu
  rw [← eu,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,diagonal_apply_ne _ ne]

noncomputable def special : SpecialLinearGroup (Fin n) K →* StatedProj (StatedSL n K) :=
  (project _).comp (SpecialLinearGroup.toGL.codRestrict _ (fun x =>
    Subgroup.subset_closure x.property))

noncomputable def symplectic : SpecialLinearGroup (Fin n) K →* StatedProj (StatedSp n K) :=
  (project _).comp (leviSp.comp SpecialLinearGroup.toGL)

theorem linear_kernel (x : SpecialLinearGroup (Fin n) K) (hx : special x = 1)
    (i j : Fin n) (ne : i ≠ j) : (x : Matrix (Fin n) (Fin n) K) i j = 0 :=
  diagonal (L:=StatedSL n K)
    (x:=⟨SpecialLinearGroup.toGL x,Subgroup.subset_closure x.property⟩) hx i j ne

theorem sp_kernel (x : SpecialLinearGroup (Fin n) K) (hx : symplectic x = 1)
    (i j : Fin n) (ne : i ≠ j) : (x : Matrix (Fin n) (Fin n) K) i j = 0 := by
  have e := diagonal (x:=leviSp (SpecialLinearGroup.toGL x)) hx (.inl i) (.inl j)
    (fun h => ne (Sum.inl.inj h))
  rw [coe_leviSp,fromBlocks_apply₁₁] at e
  exact e

end BabaiDiameter.ClassicalDegree
