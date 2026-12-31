import BabaiDiameter.LogLog.PackingSmallCore

/-! Two elementary operations on records. Keep at least half the table
at twice the mean cost, then take a largest fiber of each recorded map. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace Clusters
open Finset
variable {G Y : Type}

theorem half (E : Finset G) (ne : E.Nonempty) (c : G → ℝ) (nn : ∀ g, 0 ≤ c g) :
    ∃ T : Finset G, T ⊆ E ∧ T.Nonempty ∧ log (E.card:ℝ) ≤ 1+log (T.card:ℝ) ∧
      ∀ g ∈ T, c g ≤ 2 * (unifOn E ne).ex c := by
  let a := (unifOn E ne).ex c
  let T := E.filter fun g => c g ≤ 2*a
  let U := E.filter fun g => ¬ c g ≤ 2*a
  have tp : 0 < (E.card:ℝ) := Nat.cast_pos.mpr ne.card_pos
  have an : 0 ≤ a := (unifOn E ne).ex_nonneg c nn
  have sum : ∑ g ∈ E, c g = E.card * a := by
    change _ = (E.card:ℝ)*(∑ g ∈ E, (E.card:ℝ)⁻¹ * c g)
    rw [← mul_sum,mul_inv_cancel_left₀ tp.ne']
  have count : T.card + U.card = E.card := card_filter_add_card_filter_not _
  have h : E.card ≤ 2*T.card := by
    by_contra! no
    have un : U.Nonempty := card_pos.mp (by omega)
    have bad := sum_lt_sum_of_nonempty (s:=U) (f:=fun _ => 2*a) (g:=c) un
      (fun i hi => not_le.mp (mem_filter.mp hi).2)
    rw [sum_const,nsmul_eq_mul] at bad
    have best := bad.trans_le ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun g _ _ => nn g)).trans_eq sum)
    have large : (E.card:ℝ) ≤ 2*(U.card:ℝ) := by exact_mod_cast (show E.card ≤ 2*U.card by omega)
    linarith only [best,mul_le_mul_of_nonneg_right large an]
  have tn : T.Nonempty := card_pos.mp (by have := ne.card_pos; omega)
  refine ⟨T,filter_subset _ _,tn,?_,fun _ hg => (mem_filter.mp hg).2⟩
  have le := log_le_log tp (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (Nat.cast_pos.mpr tn.card_pos).ne'] at le
  exact le.trans (add_le_add (by linarith only [log_two_lt_d9]) le_rfl)

theorem fiber [DecidableEq Y] (T : Finset G) (ne : T.Nonempty) (q : G → Y) :
    ∃ B : Finset G, B ⊆ T ∧ B.Nonempty ∧
      log (T.card:ℝ) ≤ log (B.card:ℝ) + log ((T.image q).card:ℝ) ∧
      ∀ u ∈ B, ∀ v ∈ B, q u = q v := by
  let C (y : Y) := T.filter (fun x => q x = y)
  obtain ⟨a,_,best⟩ := exists_max_image (T.image q) (fun y => (C y).card) (ne.image _)
  have hit : Set.MapsTo q (T:Set G) (T.image q:Set Y) := fun _ h => mem_image_of_mem q h
  have num : T.card ≤ (T.image q).card * (C a).card := by
    rw [card_eq_sum_card_fiberwise hit,← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ best
  have tp := ne.card_pos
  have cp : 0 < (C a).card := Nat.pos_of_ne_zero fun z => by
    rw [z,mul_zero] at num
    exact tp.not_ge num
  refine ⟨C a,filter_subset _ _,card_pos.mp cp,?_,?_⟩
  · have le := log_le_log (Nat.cast_pos.mpr tp) (Nat.cast_le.mpr num)
    rw [Nat.cast_mul,log_mul (Nat.cast_pos.mpr (ne.image _).card_pos).ne'
      (Nat.cast_pos.mpr cp).ne',add_comm] at le
    exact le
  · intro u hu v hv
    exact (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm

theorem points {I : Type} [Fintype I] [DecidableEq I] {B : ℝ}
    (size : log (Fintype.card I) ≤ B) (T : Finset G) (ne : T.Nonempty)
    (q : G → Equiv.Perm I) (S : Finset I) :
    ∃ E : Finset G, E ⊆ T ∧ E.Nonempty ∧
      log (T.card:ℝ) ≤ log (E.card:ℝ) + S.card*B ∧
      ∀ u ∈ E, ∀ v ∈ E, ∀ i ∈ S, q u i = q v i := by
  let code (g : G) (i : S) := q g i
  obtain ⟨E,et,en,cost,eq⟩ := fiber T ne code
  refine ⟨E,et,en,cost.trans (add_le_add le_rfl ?_),
    fun u hu v hv i hi => congrFun (eq u hu v hv) ⟨i,hi⟩⟩
  apply (log_le_log (Nat.cast_pos.mpr (ne.image code).card_pos)
    (Nat.cast_le.mpr (card_le_univ _))).trans
  rw [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,log_pow]
  exact mul_le_mul_of_nonneg_left size (Nat.cast_nonneg _)

end Clusters
end BabaiDiameter.LogLog.Packing
