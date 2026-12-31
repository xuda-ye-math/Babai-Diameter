import BabaiDiameter.LogLog.DepthFinish

/-! Greedy selection with a uniform bound on the exceptional coordinates
of every original letter. Every new coordinate increases the potential by at least a half. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Real Subgroup Vtlean.NonVN
open scoped Classical

namespace Selection
open Finset
variable {G κ : Type} [Group G] [Fintype κ] {H : κ → Type}
  [∀ j, Group (H j)] [∀ j, Finite (H j)]

def coordinate (p : ∀ j, G →* H j) (X : Finset G) (j : κ) :=
  closure ((p j) '' (X:Set G))

noncomputable def potential (p : ∀ j, G →* H j) (X : Finset G) :=
  ∑ j, log (Nat.card (coordinate p X j))

theorem step (p : ∀ j, G →* H j) (X : Finset G) (x : G) :
    potential p X + ((univ.filter (fun j => p j x ∉ coordinate p X j)).card:ℝ)/2 ≤
      potential p (insert x X) := by
  unfold potential
  rw [← sum_boole,sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have inc : coordinate p X j ≤ coordinate p (insert x X) j :=
    closure_mono (Set.image_mono (coe_subset.mpr (subset_insert x X)))
  split
  · next hx =>
    exact Layers.half (lt_of_le_not_ge inc (fun rev => hx
      (rev (subset_closure ⟨x,mem_insert_self x X,rfl⟩))))
  · rw [zero_div,add_zero]
    exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (Subgroup.card_le_of_le inc))

theorem bound (p : ∀ j, G →* H j) (X : Finset G) {C : ℝ}
    (size : ∀ j, log (Nat.card (H j)) ≤ C) :
    potential p X ≤ (Fintype.card κ:ℝ)*C := by
  unfold potential
  have point (j : κ) : log (Nat.card (coordinate p X j)) ≤ C :=
    (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
      (Nat.cast_le.mpr (coordinate p X j).card_le_card_group)).trans (size j)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ => point j)

theorem greedy (p : ∀ j, G →* H j) (A : Finset G) {B D : ℝ}
    (bp : 1000 ≤ B) (dp : 0 < D) (num : (Fintype.card κ:ℝ) ≤ D)
    (size : ∀ j, log (Nat.card (H j)) ≤ B^6) :
    ∃ X : Finset G, X ⊆ A ∧ (X.card:ℝ) ≤ B^100 ∧
      ∀ x ∈ A, ((univ.filter (fun j => p j x ∉ coordinate p X j)).card:ℝ) ≤ D/B^30 := by
  have b1 : 1 ≤ B := by linarith
  have b0 := zero_lt_one.trans_le b1
  let N := ⌈4*B^36⌉₊
  have small : (N:ℝ) ≤ B^100 := by
    apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*B^36)).le.trans
    apply le_trans _ (pow_le_pow_right₀ b1 (by decide : 37 ≤ 100))
    linarith only [one_le_pow₀ (n:=36) b1,
      mul_le_mul_of_nonneg_right bp (pow_nonneg b0.le 36)]
  by_contra! fail
  have build (n : ℕ) (hn : n ≤ N) :
      ∃ X : Finset G, X ⊆ A ∧ X.card ≤ n ∧ (n:ℝ)*(D/B^30)/2 ≤ potential p X := by
    induction n with
    | zero =>
      refine ⟨∅,empty_subset _,le_rfl,?_⟩
      rw [Nat.cast_zero,zero_mul,zero_div]
      exact sum_nonneg fun _ _ => Layers.card_log _
    | succ n ih =>
      obtain ⟨X,sub,card,lower⟩ := ih (Nat.le_of_succ_le hn)
      have fits := (Nat.cast_le.mpr (card.trans (Nat.le_of_succ_le hn))).trans small
      obtain ⟨x,hx,many⟩ := fail X sub fits
      refine ⟨insert x X,insert_subset hx sub,(card_insert_le _ _).trans (Nat.succ_le_succ card),?_⟩
      rw [Nat.cast_succ]
      linarith only [lower,many,step p X x]
  obtain ⟨X,_,_,lower⟩ := build N le_rfl
  have top := (bound p X size).trans (mul_le_mul_of_nonneg_right num (by positivity))
  have cost : (4*B^36)*(D/B^30)/2 = 2*(D*B^6) := by field_simp; ring
  have count : 4*B^36 ≤ (N:ℝ) := Nat.le_ceil _
  linarith only [top,lower,cost,mul_le_mul_of_nonneg_right count
    (by positivity : 0 ≤ D/B^30),show 0 < D*B^6 by positivity]

end Selection
end BabaiDiameter.LogLog.Packing
