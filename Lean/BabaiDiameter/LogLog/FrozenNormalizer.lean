import BabaiDiameter.LogLog.FrozenMarked

/-! Equality at radii separated by four makes every marked letter normalize
the chosen paired subgroup. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Subgroup Vtlean.NonVN
open scoped commutatorElement

variable {F I : Type} [Group F] {S : Finset (F × Equiv.Perm I)}
  {Z j r s : ℕ} {P Q : Finset I}

theorem paired_conjugate (same : paired S j P r = paired S j P (r+4))
    {x : F × Equiv.Perm I} (short : x ∈ ball S 1) (fix : x ∈ anchors F P)
    (y : F × Equiv.Perm I) (hy : y ∈ paired S j P r) :
    x*y*x⁻¹ ∈ paired S j P r := by
  let c : (F × Equiv.Perm I) →* (F × Equiv.Perm I) := (MulAut.conj x).toMonoidHom
  have le : paired S j P r ≤ (paired S j P (r+4)).comap c := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    change x*g*x⁻¹ ∈ paired S j P (r+4)
    apply Subgroup.subset_closure
    refine ⟨?_,Subgroup.Normal.conj_mem _ hg.2.1 x.1,
      (anchors F P).mul_mem ((anchors F P).mul_mem fix hg.2.2) ((anchors F P).inv_mem fix)⟩
    have len := (wordBalls S).conjugate zero_le_one (Nat.cast_nonneg r) short hg.1
    exact ball_mono (show (2:ℝ)*1+r ≤ ↑(r+4:ℕ) by push_cast; linarith) len
  rw [same]
  exact le hy

theorem paired_normalizer (same : paired S j P r = paired S j P (r+4)) :
    Subgroup.closure (mark S P) ≤ Subgroup.normalizer (paired S j P r : Set (F × Equiv.Perm I)) := by
  apply (Subgroup.closure_le _).mpr
  intro x hx
  have short : x ∈ ball S 1 := subset_ball le_rfl hx.1
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  refine ⟨paired_conjugate same short hx.2 y,fun hy => ?_⟩
  have e := paired_conjugate same (mem_ball_inv short) ((anchors F P).inv_mem hx.2) _ hy
  rwa [inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at e

theorem paired_map_normalizer (same : paired S j P r = paired S j P (r+4)) :
    (Subgroup.closure (mark S P)).map (MonoidHom.fst F (Equiv.Perm I)) ≤
      Subgroup.normalizer (((paired S j P r).map (MonoidHom.fst F (Equiv.Perm I))) : Set F) :=
  (Subgroup.map_mono (paired_normalizer same)).trans (Subgroup.le_normalizer_map _)

end BabaiDiameter.LogLog.Frozen
