import BabaiDiameter.Sharing.Movement

/-! Sum over the original matrix coordinates to avoid multiplying the number of labels. -/
set_option autoImplicit false
namespace BabaiDiameter.Sharing
open Subgroup Sections Real
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H] {T : ι → Type*} [∀ i, Group (T i)]
  {δ : G →* (∀ i, T i)} {A B D : Subgroup G} {i : ι} {S : Set ι}
open Detection
variable [Finite ι] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]
  {m : ℕ} {L : Subgroup H} {p : L →* (∀ i, T i)} {b : ℝ}
  {I J : Type*} [Fintype I] {e : I → J}

open Finset Blocks
open scoped Classical

omit [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)] in
theorem add_weight {R : ι → J → Prop} {c : ℝ}
    (low : ∀ i, b ≤ 8 * Blocks.weight e (R i))
    (high : ∀ j, (({i | R i j} : Set ι).ncard:ℝ) ≤ c) :
    (Nat.card ι:ℝ) * b ≤ 8 * (Fintype.card I * c) := by
  let : Fintype ι := Fintype.ofFinite _
  have h := sum_le_sum (s:=univ) fun i _ => low i
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  rw [Nat.card_eq_fintype_card]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold Blocks.weight
  rw [sum_comm]
  have k (x : I) (_ : x ∈ univ) : ∑ i, (if R i (e x) then (1:ℝ) else 0) ≤ c := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have eq : ({i | R i (e x)} : Set ι).ncard = (univ.filter fun i => R i (e x)).card := by
      rw [← Set.ncard_coe_finset]
      congr
      ext
      simp
    exact eq ▸ high (e x)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) k

theorem by_label (na : ∀ i, ¬ IsMulCommutative (T i))
    [Finite L] [Finite G] (onto : Function.Surjective p)
    (endAt : Layers.term p.ker m = ⊥) {u : ι → L} (a : ∀ i, Active p m i (u i))
    (f : L →* G) :
    (({i | f (u i) ≠ 1} : Set ι).ncard:ℝ) ≤ 2 * log (Nat.card G) := by
  have pn : p.range.Normal := by rw [p.range_eq_top_of_surjective onto]; infer_instance
  have sub : {i | f (u i) ≠ 1} ⊆ live p f.ker :=
    fun i h => survives na onto endAt (a i) (fun e => h (MonoidHom.mem_ker.mp e))
  apply (Nat.cast_le.mpr (Set.ncard_le_ncard sub)).trans
  apply (by_order na _).trans
  rw [index_ker]
  exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr f.range.card_le_card_group)) (by norm_num)

end BabaiDiameter.Sharing
