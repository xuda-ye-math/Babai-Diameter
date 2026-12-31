import BabaiDiameter.LogLog.PackingSmallCore

/-! Close rows are connected. For a large entry in column j, a separating
level in column j confines the entire component to a set of small cardinality. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace Clusters
open Finset
variable {I : Type} [Fintype I] {B : ℝ} {F : I → I → ℝ}

def Near (B : ℝ) (F : I → I → ℝ) (x y : I) := ∀ j, |F x j - F y j| ≤ 1/B^500

noncomputable def block (B : ℝ) (F : I → I → ℝ) (x : I) :=
  univ.filter (Relation.EqvGen (Near B F) x)

theorem mem_block {x y : I} : y ∈ block B F x ↔ Relation.EqvGen (Near B F) x y :=
  by simp [block]

theorem block_eq {x y z : I} (h : z ∈ block B F x) (k : z ∈ block B F y) :
    block B F x = block B F y := by
  have xy := Relation.EqvGen.trans x z y (mem_block.mp h)
    (Relation.EqvGen.symm y z (mem_block.mp k))
  have yx := Relation.EqvGen.symm x y xy
  ext a
  exact mem_block.trans (Iff.trans
    ⟨Relation.EqvGen.trans _ _ _ yx,Relation.EqvGen.trans _ _ _ xy⟩ mem_block.symm)

theorem level_cost (bp : 1000 ≤ B) {n : ℕ} (hn : (n:ℝ) ≤ 3*B^200) :
    1/(2*B^200) + n*(1/B^500) ≤ 1/B^200 := by
  have b : 1 ≤ B := by linarith
  have count : 2*(n:ℝ)*B^200 ≤ B^500 := by
    apply le_trans _ (pow_le_pow_right₀ b (by decide : 401 ≤ 500))
    have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ B^200)
    rw [pow_succ B 400]
    have u := mul_le_mul_of_nonneg_left (by linarith : 6 ≤ B) (show 0 ≤ B^400 by positivity)
    linarith only [h,u]
  have p : 0 < B := by linarith
  have tiny : (n:ℝ)*(1/B^500) ≤ 1/(2*B^200) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [count]
  exact (add_le_add le_rfl tiny).trans_eq (by field_simp; ring)

set_option maxRecDepth 4096 in
theorem small (bp : 1000 ≤ B) (nn : ∀ i j, 0 ≤ F i j)
    (col : ∀ j, ∑ i, F i j = 1) (x j : I) (high : 1/B^200 < F x j) :
    ((block B F x).card:ℝ) ≤ 2*B^200 := by
  have b : 0 < B := by linarith
  let D (n : ℕ) := univ.filter (fun z => 1/B^200 ≤ F z j + n*(1/B^500))
  have mem (n : ℕ) (z : I) : z ∈ D n ↔ 1/B^200 ≤ F z j + n*(1/B^500) := by simp [D]
  have cap (n : ℕ) (le : (n:ℝ) ≤ 3*B^200) : ((D n).card:ℝ) ≤ 2*B^200 := by
    have h (z : I) (hz : z ∈ D n) : 1/(2*B^200) ≤ F z j :=
      le_of_add_le_add_right ((level_cost bp le).trans ((mem n z).mp hz))
    have total := (sum_le_sum h).trans ((sum_le_univ_sum_of_nonneg
      (fun z => nn z j)).trans_eq (col j))
    rwa [sum_const,nsmul_eq_mul,mul_one_div,div_le_iff₀ (by positivity),one_mul] at total
  have increasing (n : ℕ) : D n ⊆ D (n+1) := by
    intro z hz
    exact (mem _ z).mpr (((mem _ z).mp hz).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ n)) (by positivity))))
  let N := ⌊3*B^200⌋₊
  have ub : (N:ℝ) ≤ 3*B^200 := Nat.floor_le (by positivity)
  have gap : ∃ n < N, D (n+1) ⊆ D n := by
    by_contra! h
    have grow (n : ℕ) (hn : n ≤ N) : n ≤ (D n).card := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        exact lt_of_le_of_lt (ih (by omega))
          (card_lt_card (lt_of_le_not_ge (increasing n) (h n hn)))
    have count := (Nat.cast_le.mpr (grow N le_rfl)).trans (cap N ub)
    have hN : 3*B^200 < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hN,count,one_le_pow₀ (n:=200) (by linarith : 1 ≤ B)]
  obtain ⟨n,hn,fix⟩ := gap
  have edge (u v : I) (e : Near B F u v) (hu : u ∈ D n) : v ∈ D n := by
    apply fix
    rw [mem, Nat.cast_succ]
    linarith only [(mem _ _).mp hu,(abs_le.mp (e j)).2]
  have closed (u v : I) (h : Relation.EqvGen (Near B F) u v) : u ∈ D n ↔ v ∈ D n := by
    induction h with
    | rel u v h => exact ⟨edge u v h,edge v u (fun j => by rw [abs_sub_comm]; exact h j)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jk => exact ih.trans jk
  have base : x ∈ D n := (mem _ _).mpr (high.le.trans (le_add_of_nonneg_right (by positivity)))
  have sub : block B F x ⊆ D n := fun y h => (closed x y (mem_block.mp h)).mp base
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (cap n ((Nat.cast_le.mpr hn.le).trans ub))

end Clusters
end BabaiDiameter.LogLog.Packing
