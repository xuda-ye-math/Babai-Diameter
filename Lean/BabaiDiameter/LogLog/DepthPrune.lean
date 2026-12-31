import BabaiDiameter.LogLog.DepthData
import BabaiDiameter.Length.Soluble

/-! Choose a subtable maximizing its cardinality less the total weight of
its realizable records. Removing a cell destroys at least its own record. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Real Finset

def cell {α J : Type} [DecidableEq J] (σ : α → Equiv.Perm J)
    (E : Finset α) (r : List (J × J)) :=
  E.filter fun x => ∀ p ∈ r, σ x p.1 = p.2

theorem mem_cell {α J : Type} [DecidableEq J] {σ : α → Equiv.Perm J}
    {E : Finset α} {r : List (J × J)} {x : α} :
    x ∈ cell σ E r ↔ x ∈ E ∧ ∀ p ∈ r, σ x p.1 = p.2 := mem_filter

noncomputable section
namespace Prune
variable {α J : Type} [Fintype J] [DecidableEq J] (σ : α → Equiv.Perm J)

private def live (F : Finset α) (l : ℕ) :=
  univ.filter fun r : Fin l → J × J => (cell σ F (List.ofFn r)).Nonempty

private def price (b P : ℝ) (l : ℕ) := b/4/(2*P^2)^l

private def penalty (b P : ℝ) (n : ℕ) (F : Finset α) :=
  ∑ l ∈ range (n+1), ((live σ F l).card:ℝ) * price b P l

private theorem mono {F H : Finset α} (sub : H ⊆ F) (l : ℕ) :
    live σ H l ⊆ live σ F l := by
  intro r hr
  obtain ⟨x,hx⟩ := (mem_filter.mp hr).2
  obtain ⟨h,ok⟩ := mem_cell.mp hx
  exact mem_filter.mpr ⟨mem_univ _,x,mem_cell.mpr ⟨sub h,ok⟩⟩

private theorem nonneg {b P : ℝ} (bn : 0 ≤ b) (n : ℕ) (F : Finset α) :
    0 ≤ penalty σ b P n F := by
  unfold penalty price
  exact sum_nonneg fun _ _ => by positivity

private theorem budget {b P : ℝ} (bn : 0 ≤ b) (pp : 0 < P)
    (dim : (Fintype.card J:ℝ) ≤ P) (n : ℕ) (F : Finset α) :
    penalty σ b P n F ≤ b/2 := by
  have bound (l : ℕ) : ((live σ F l).card:ℝ) * price b P l ≤ b/4*(1/2:ℝ)^l := by
    have card := card_le_univ (live σ F l)
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] at card
    have c := Nat.cast_le (α:=ℝ) |>.mpr card
    rw [Nat.cast_pow,Nat.cast_mul,← sq] at c
    have count := c.trans (pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) dim 2) l)
    unfold price
    apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ b/4/(2*P^2)^l)).trans_eq
    rw [mul_pow,div_pow,one_pow]
    field_simp
  have geom : (∑ l ∈ range (n+1), (1/2:ℝ)^l) ≤ 2 := by
    linarith only [geom_sum_mul (1/2:ℝ) (n+1),pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (n+1)]
  unfold penalty
  apply (sum_le_sum fun l _ => bound l).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left geom (by positivity : 0 ≤ b/4)).trans_eq (by ring)

private theorem loss [DecidableEq α] {b P : ℝ} (bn : 0 ≤ b)
    {n : ℕ} (F : Finset α) (r : List (J × J)) (len : r.length ≤ n)
    (ne : (cell σ F r).Nonempty) :
    price b P r.length ≤ penalty σ b P n F - penalty σ b P n (F \ cell σ F r) := by
  let H := F \ cell σ F r
  have inc (l : ℕ) : live σ H l ⊆ live σ F l := mono σ sdiff_subset l
  have strict : live σ H r.length ⊂ live σ F r.length := by
    refine ⟨inc _,fun back => ?_⟩
    have ok : r.get ∈ live σ F r.length :=
      mem_filter.mpr ⟨mem_univ _,by rwa [List.ofFn_get]⟩
    have test := (mem_filter.mp (back ok)).2
    rw [List.ofFn_get] at test
    obtain ⟨x,hx⟩ := test
    obtain ⟨h,matchRaw⟩ := mem_cell.mp hx
    obtain ⟨hF,no⟩ := mem_sdiff.mp h
    exact no (mem_cell.mpr ⟨hF,matchRaw⟩)
  have one : ((live σ H r.length).card:ℝ)+1 ≤ (live σ F r.length).card := by
    exact_mod_cast (show (live σ H r.length).card+1 ≤ _ from card_lt_card strict)
  have pn (l : ℕ) : 0 ≤ price b P l := by unfold price; positivity
  unfold penalty
  rw [← sum_sub_distrib]
  apply le_trans _ (single_le_sum (fun l _ => sub_nonneg.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (inc l))) (pn l)))
    (mem_range.mpr (Nat.lt_succ_of_le len)))
  rw [← sub_mul]
  exact le_mul_of_one_le_left (pn _) (by linarith only [one])

private theorem log_bound {b P c : ℝ} {l : ℕ} (bp : 0 < b) (lo : 10 ≤ P)
    (h : price b P l ≤ c) : log b - log c ≤ 4*(1+(l:ℝ))*log P := by
  have pp : 0 < P := by linarith
  have hlog := log_le_log (by unfold price; positivity : 0 < price b P l) h
  rw [price,log_div (by positivity) (by positivity),log_div bp.ne' (by norm_num),
    log_pow,log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at hlog
  have low : log 2 ≤ log P := log_le_log (by norm_num) (by linarith)
  have high : log 4 ≤ log P := log_le_log (by norm_num) (by linarith)
  have nn : 0 ≤ log P := log_nonneg (by linarith)
  linarith only [hlog,high,nn,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg l),
    mul_nonneg (Nat.cast_nonneg l) nn]

end Prune

open Prune in
theorem prune {α J : Type} [DecidableEq α] [Fintype J] [DecidableEq J] [Nonempty J]
    (σ : α → Equiv.Perm J) (E : Finset α) (ne : E.Nonempty) (n : ℕ)
    {P : ℝ} (lo : 10 ≤ P) (dim : (Fintype.card J:ℝ) ≤ P) :
    ∃ F : Finset α, F ⊆ E ∧ F.Nonempty ∧
      Real.log (E.card:ℝ)-Real.log 2 ≤ Real.log (F.card:ℝ) ∧
      ∀ r : List (J × J), r.length ≤ n → (cell σ F r).Nonempty →
        Real.log (E.card:ℝ)-Real.log ((cell σ F r).card:ℝ) ≤
          4*(1+(r.length:ℝ))*Real.log P := by
  let score (F : Finset α) := (F.card:ℝ) - penalty σ E.card P n F
  obtain ⟨F,mem,best⟩ := exists_max_image E.powerset score (powerset_nonempty _)
  have sub := mem_powerset.mp mem
  have bp : 0 < (E.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have half : (E.card:ℝ)/2 ≤ F.card := by
    have compare := best E (mem_powerset.mpr (Finset.Subset.refl _))
    unfold score at compare
    linarith only [compare,Prune.budget σ bp.le (by linarith) dim n E,
      Prune.nonneg σ (P:=P) bp.le n F]
  have fp := (by positivity : 0 < (E.card:ℝ)/2).trans_le half
  refine ⟨F,sub,card_pos.mp (Nat.cast_pos.mp fp),?_,?_⟩
  · rw [← log_div bp.ne' (by norm_num)]
    exact log_le_log (by positivity) half
  intro r len test
  have inc : cell σ F r ⊆ F := fun _ h => (mem_cell.mp h).1
  have count : ((F \ cell σ F r).card:ℝ)+(cell σ F r).card = F.card := by
    exact_mod_cast card_sdiff_add_card_eq_card inc
  have compare := best (F \ cell σ F r) (mem_powerset.mpr (sdiff_subset.trans sub))
  unfold score at compare
  apply log_bound bp lo
  linarith only [compare,count,loss σ (P:=P) bp.le F r len test]

end
end BabaiDiameter.LogLog.Depth
