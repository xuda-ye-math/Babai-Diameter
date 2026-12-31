import BabaiDiameter.LogLog.Radical

/-! A faithful permutation representation supplies an exact local chart.
Each moved point contributes at least one to the squared displacement
through the corresponding diagonal entry. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Moving
open Matrix Equiv.Perm Finset
variable {I L : Type} [Fintype I] [DecidableEq I] [Group L]

theorem distance (u : Equiv.Perm I) :
    (u.support.card:ℝ) ≤ (UnitaryRep.ofMulAction (Equiv.Perm I) I u - 1).frobeniusNorm^2 := by
  let A := UnitaryRep.ofMulAction (Equiv.Perm I) I u - 1
  rw [frobeniusNorm_sq]
  calc
    _ = ∑ _i ∈ u.support, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ u.support, ∑ j, ‖A i j‖ ^ 2 := by
      apply sum_le_sum
      intro i hi
      have ne := mem_support.mp hi
      have h : A i i = -1 := by
        unfold A
        rw [Matrix.sub_apply,UnitaryRep.ofMulAction_apply,
          Equiv.Perm.smul_def,ite_eq_right ne.symm,one_apply_eq,zero_sub]
      apply le_trans _ (single_le_sum (f:=fun j => ‖A i j‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
      simp [h]
    _ ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
        sum_nonneg fun _ _ => sq_nonneg _

theorem separate {u : Equiv.Perm I} (ne : u ≠ 1) (z : ℂ) :
    1 ≤ (UnitaryRep.ofMulAction (Equiv.Perm I) I u - z • (1 : Matrix I I ℂ)).opNorm := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ i := by
    by_contra! fixed
    exact ne (Equiv.Perm.ext fixed)
  apply le_trans _ (norm_apply_le_opNorm _ (u i) i)
  rw [Matrix.sub_apply,UnitaryRep.ofMulAction_apply,Equiv.Perm.smul_def,ite_eq_left rfl,
    Matrix.smul_apply,Matrix.one_apply_ne hi,smul_zero,sub_zero,norm_one]

variable [Nonempty I] {V : BallSystem L} {r Y : ℝ}

theorem model (p : L →* Equiv.Perm I) (inj : Function.Injective p)
    (start : 0 ≤ r) (large : 10^10 ≤ Y) (size : (Fintype.card I:ℝ) ≤ Y)
    (move : ∀ g ∈ V.sets (r*Y^200), g ≠ 1 →
      (Fintype.card I:ℝ) ≤ 8*↑(Nat.card {i:I // p g i ≠ i})) :
    ∃ M : L → Matrix I I ℂ, Blocks.Chart V r Y M ∧
      Detection.Lower V r Y M (max 2 ((Fintype.card I:ℝ)/8)) := by
  let U := UnitaryRep.ofMulAction (Equiv.Perm I) I
  have nt (g : L) (ne : g ≠ 1) : p g ≠ 1 := fun h => ne (inj (h.trans (map_one p).symm))
  have yp : 0 < Y := by linarith only [large]
  have err : 0 ≤ Diagonal.tiny Y 1000 := by unfold Diagonal.tiny; positivity
  refine ⟨fun g => U (p g),⟨large,start,size,?_,?_⟩,le_max_left _ _,?_⟩
  · refine ⟨inferInstance,err,V.one (by positivity),fun _ h => V.inv h,
      fun _ _ => U.mem_unitaryGroup _,by rw [map_one,map_one],?_,?_⟩
    · intro g _
      rw [map_inv]
      exact U.map_inv' _
    · intro x _ y _ _
      rw [map_mul,map_mul,sub_self,opNorm_zero]
      exact err
  · intro g _ ne z _
    exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1) (separate (nt g ne) z)
  · intro g hg ne
    apply le_trans _ (distance (p g))
    apply max_le
    · exact_mod_cast two_le_card_support_of_ne_one (nt g ne)
    · have h := move g hg ne
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
      unfold support
      linarith only [h]

end BabaiDiameter.LogLog.Moving
