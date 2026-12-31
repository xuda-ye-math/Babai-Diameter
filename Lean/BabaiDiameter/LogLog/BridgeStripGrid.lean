import BabaiDiameter.LogLog.BridgeStripCommutator

/-! A finite family of disjoint open strips and a minimizing threshold. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Strip
open ContinuousLinearMap

variable {d : ℕ} {A C : E d →L[ℝ] E d}

def center (a δ : ℝ) (n : ℕ) := a + (2 * (n:ℝ) + 1) * δ

theorem center_gap {a δ : ℝ} {m n : ℕ} (δp : 0 < δ) (h : m < n) :
    center a δ m + δ ≤ center a δ n - δ := by
  have k : (m:ℝ)+1 ≤ n := by exact_mod_cast h
  unfold center
  linarith only [mul_le_mul_of_nonneg_right k δp.le]

namespace Diag
variable (q : Diag A) {a δ : ℝ}

theorem bands_disjoint (δp : 0 < δ) {m n : ℕ} (h : m < n) :
    Disjoint (q.band (center a δ m) δ) (q.band (center a δ n) δ) := by
  apply Finset.disjoint_left.mpr
  intro i hm hn
  have u := (abs_lt.mp (Finset.mem_filter.mp hm).2).2
  have v := (abs_lt.mp (Finset.mem_filter.mp hn).2).1
  linarith only [u,v,center_gap (a:=a) δp h]

theorem few (δp : 0 < δ) {M : ℕ} (mp : 0 < M) :
    ∃ n < M, (M:ℝ) * (q.band (center a δ n) δ).card ≤ (q.above a).card := by
  let f := fun n => q.band (center a δ n) δ
  let S := Finset.range M
  have disj : (S:Set ℕ).PairwiseDisjoint f := by
    intro m _ n _ h
    rcases lt_or_gt_of_ne h with k|k
    · exact q.bands_disjoint δp k
    · exact (q.bands_disjoint δp k).symm
  have sub : S.biUnion f ⊆ q.above a := by
    intro i hi
    obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp hi
    have k : center a δ m - δ < q.val i := by
      linarith only [(abs_lt.mp (Finset.mem_filter.mp hm).2).1]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold center at k
    linarith only [k,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) δp.le]
  obtain ⟨n,hn,least⟩ := S.exists_min_image (fun i => (f i).card) (Finset.nonempty_range_iff.mpr mp.ne')
  refine ⟨n,Finset.mem_range.mp hn, ?_⟩
  have k := (Finset.sum_le_sum least).trans_eq (Finset.card_biUnion disj).symm
  rw [Finset.sum_const, smul_eq_mul, Finset.card_range] at k
  exact_mod_cast k.trans (Finset.card_le_card sub)

end Diag

end Strip

end BabaiDiameter.LogLog.Bridge
