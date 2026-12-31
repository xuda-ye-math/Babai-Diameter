import BabaiDiameter.LogLog.WeightedTotal
import BabaiDiameter.Sharing.Columns

/-! Visible factors in the column action. In each block, their joint order is
bounded by the order of the automorphism group of the column group. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real Sharing Detection Subgroup Blocks
open scoped Classical
variable {ι : Type} [Finite ι] {T : ι → Type} [∀ i, Group (T i)]
  [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)] {m : ℕ}

namespace Weighted

theorem by_label {H K : Type} [Group H] [Group K] [Finite K]
    {L : Subgroup H} [Finite L] {p : L →* (∀ i, T i)} (na : ∀ i, ¬ IsMulCommutative (T i))
    (onto : Function.Surjective p) (endAt : Layers.term p.ker m = ⊥) {u : ι → L}
    (a : ∀ i, Active p m i (u i)) (f : L →* K) :
    weightSum T {i | f (u i) ≠ 1} ≤ log (Nat.card K) := by
  have pn : p.range.Normal := by rw [p.range_eq_top_of_surjective onto]; infer_instance
  have sub : {i | f (u i) ≠ 1} ⊆ live p f.ker :=
    fun i h => survives na onto endAt (a i) (fun e => h (MonoidHom.mem_ker.mp e))
  apply ((weightSum_mono T sub).trans (order na _)).trans
  rw [index_ker]
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr f.range.card_le_card_group)

end Weighted

variable {G I J : Type} [Group G] {D : Subgroup G} {b : ℝ} [Fintype I] {e : I → J}
  [DecidableEq J] [Fintype J] [DecidableEq I]
  {M : G → Matrix I I ℂ} {V : BallSystem G} {s Y : ℝ} {σ : G → Equiv.Perm J}
  {χ : J → G → ℂˣ} {E : Set G}

theorem Weighted.column (na : ∀ i, ¬ IsMulCommutative (T i))
    (h : Columns.Setting V s Y D M e σ χ) (w : Columns.Window V s Y D E)
    {A : Subgroup (Columns.Target χ E)} {p : A →* (∀ i, T i)}
    (onto : Function.Surjective p) (endAt : Layers.term p.ker m = ⊥)
    {u : ι → A} (a : ∀ i, Active p m i (u i)) (j : J) {d : ℕ} (le : dim e j ≤ d) :
    weightSum T {i | (u i).val j ≠ 1} ≤ 8 * log (2*d)^2 := by
  have := h.finite_target w
  have := h.finite w j
  let g := (Pi.evalMonoidHom (fun j => MulAut (Columns.colGroup χ j E)) j).comp A.subtype
  apply (Weighted.by_label na onto endAt a g).trans
  linarith only [automorphism_cost ((h.order w j).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)))]

theorem weighted_columns
    (na : ∀ i, ¬ IsMulCommutative (T i)) (h : Columns.Setting V s Y D M e σ χ)
    (w : Columns.Window V s Y D E)
    {A : Subgroup (Columns.Target χ E)}
    (v : Visible T A m (fun u => u ≠ 1 → b ≤ 8 * Blocks.weight e (fun j => u j ≠ 1))) :
    weightSum T Set.univ * b ≤ 128 * Fintype.card I * log (2*Fintype.card I)^2 := by
  obtain ⟨p,f,l,t⟩ := v.data
  choose u a k using t
  have low (i) : b ≤ 8 * Blocks.weight e (fun j => (u i).val j ≠ 1) :=
    k i (fun c => (a i).2 (Subtype.ext c))
  have high (j) := Weighted.column na h w f l a j (dim_le (e:=e) j)
  apply (Weighted.add_weight (R:=fun i j => (u i).val j ≠ 1) (by norm_num) low high).trans
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))
    (sq_nonneg (log (2*Fintype.card I)))]

theorem plain_columns
    (na : ∀ i, ¬ IsMulCommutative (T i)) (h : Columns.Setting V s Y D M e σ χ)
    (w : Columns.Window V s Y D E)
    {A : Subgroup (Columns.Target χ E)} (v : Visible T A m (fun _ => True)) :
    weightSum T Set.univ ≤ 1000 * Fintype.card I := by
  obtain ⟨p,f,l,t⟩ := v.data
  choose u a _ using t
  have hits (i) : ∃ j, (u i).val j ≠ 1 := by
    by_contra! all
    exact (a i).2 (Subtype.ext (funext all))
  apply (Weighted.cover T (fun j => {i | (u i).val j ≠ 1}) hits).trans
  rw [← dim_sum e,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply (Weighted.column na h w f l a j le_rfl).trans
  have pos : (1:ℝ) ≤ dim e j := by exact_mod_cast dim_pos h.onto j
  linarith only [pos,Weighted.log_square (show 1 ≤ 2 * (dim e j:ℝ) by linarith)]

end BabaiDiameter.LogLog
