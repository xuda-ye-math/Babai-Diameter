import BabaiDiameter.Stated.Matrices

/-! A permutation moving few coordinates gives a matrix of small displacement rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Stated
open CFSG.Open Matrix Module Carriers
open Real (log log_le_log log_nonneg log_pow)
variable {G K I : Type} [Group G] [Field K] [Fintype I] [DecidableEq I]
  {H : Subgroup (GL I K)}

open Equiv Submodule
open scoped commutatorElement

noncomputable def perm : Perm I →* GL I K :=
  MonoidHom.toHomUnits permMatrixHom

theorem coe_perm (s : Perm I) : (perm (K:=K) s : Matrix I I K) = s⁻¹.permMatrix K := rfl

theorem entry (s : Perm I) (i j : I) :
    (perm (K:=K) s : Matrix I I K) i j = if i = s j then 1 else 0 := by
  rw [coe_perm,Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]
  simp only [Option.mem_def,Option.some.injEq,Perm.inv_eq_iff_eq]

theorem nonscalar {s : Perm I} (ne : s ≠ 1) : perm s ∉ StatedScalars I K := by
  obtain ⟨j,hj⟩ : ∃ j, s j ≠ j := by
    by_contra! eq
    exact ne (Equiv.ext eq)
  rintro ⟨u,hu⟩
  have t := congrArg (fun A : GL I K => (A : Matrix I I K) (s j) j) hu
  simp [GeneralLinearGroup.coe_scalar,scalar_apply,hj,entry] at t

theorem rank_bound (s : Perm I) : ((perm (K:=K) s : Matrix I I K) - 1).rank ≤ s.support.card := by
  let A := (perm (K:=K) s : Matrix I I K) - 1
  let b := fun j : s.support => A.col j.val
  have le : span K (Set.range A.col) ≤ span K (Set.range b) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j ∈ s.support
    · exact subset_span ⟨⟨j,hj⟩,rfl⟩
    have eq : s j = j := not_ne_iff.mp (mt Perm.mem_support.mpr hj)
    have z : A.col j = 0 := by
      funext i
      simp [A,col,entry,eq,Matrix.one_apply]
    rw [z]
    exact zero_mem _
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (finrank_mono le).trans ((finrank_range_le_card b).trans (Fintype.card_coe _).le)

theorem hasRoot {s : Perm I} (h : perm s ∈ H) (ne : s ≠ 1) (size : s.support.card ≤ 100) :
    HasRoot H :=
  ⟨⟨_,h⟩,nonscalar ne,(rank_bound s).trans size⟩

end BabaiDiameter.Stated
