import BabaiDiameter.LogLog.DepthTreeTests

/-! A nontrivial derived term has a balanced tree with short conjugators at its leaves. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Depth
open Subgroup Vtlean.NonVN Real Layers
open scoped commutatorElement

namespace Tree
variable {G : Type} [Group G] {F : Finset G} {S : Set G} {P : ℝ} {m J i h : ℕ}

variable [Finite G]

/-- Each child can be expanded in the test obtained by fixing the other sibling. -/
theorem replace_all (gen : closure (F : Set G) = ⊤)
    (large : 10^10 ≤ P) (size : log (Nat.card G) ≤ P^5)
    (mp : 1 ≤ m) (ms : (m:ℝ) ≤ P) (j : (4:ℝ)^J ≤ P)
    (test : Limit F P m J) (sub : S ⊆ (F : Set G))
    {C : Subgroup G} (T : Test F P h C) (fit : i+h ≤ J)
    (incl : normalClosure (seeds F S m i) ≤ C) : derived (normalClosure S) i ≤ C := by
  induction i generalizing h C with
  | zero => exact incl
  | succ i ih =>
    let N := normalClosure (seeds F S m i)
    let D := derived (normalClosure S) i
    have hi : i ≤ J := by omega
    have small := short sub large ms j hi
    have init (x : G) (hx : x ∈ seeds F S m i) : checks F (seeds F S m i) C m x := by
      rintro _ ⟨g,hg,y,hy,rfl⟩
      exact incl (subset_normalClosure ⟨x,hx,y,hy,g,hg,rfl⟩)
    have first : ⁅N,N⁆ ≤ C :=
      replace gen large size mp ms j test T (by omega) small init
    have step (L : Subgroup G) [L.Normal] (cost : Controlled (wordBalls F) (P^10) L)
        (ok : ⁅N,L⁆ ≤ C) : ⁅D,L⁆ ≤ C := by
      obtain ⟨K,TK,iffK⟩ := sibling T L cost
      exact (iffK _).mp (ih TK (by omega) ((iffK _).mpr ok))
    have ctlN : Controlled (wordBalls F) (P^10) N :=
      controlled gen large size j (Nat.zero_le _) small
    have ctlD : Controlled (wordBalls F) (P^10) D :=
      controlled gen large size j hi (short sub large ms j (Nat.zero_le _))
    have : D.Normal := by
      unfold D
      rw [derived_term]
      exact Layers.normal _ _
    exact step D ctlD ((commutator_comm N D).le.trans (step N ctlN first))

end Tree

theorem short_tree {G : Type} [Group G] [Finite G] (F : Finset G)
    (gen : closure (F : Set G) = ⊤) {P : ℝ} (large : 10^10 ≤ P)
    (size : log (Nat.card G) ≤ P^5) {m J : ℕ} (mp : 1 ≤ m) (ms : (m:ℝ) ≤ P)
    (j : (4:ℝ)^J ≤ P) (test : Limit F P m J) (S : Set G) (sub : S ⊆ (F : Set G))
    (non : derived (normalClosure S) J ≠ ⊥) :
    ∃ x ∈ values {v : G | ∃ a ∈ S, ∃ g ∈ ball F ((J:ℝ)*m), g*a*g⁻¹ = v} J, x ≠ 1 := by
  by_contra! trivial
  have incl : normalClosure (Tree.seeds F S m J) ≤ ⊥ := by
    apply normalClosure_le_normal
    intro x hx
    have mem := Tree.expand (le_refl (0:ℝ)) (one_ball F 0) hx
    rw [one_mul, inv_one, mul_one, zero_add] at mem
    exact mem_bot.mpr (trivial x mem)
  exact non (bot_unique (Tree.replace_all gen large size mp ms j test sub Test.start
    (by omega) incl))

end BabaiDiameter.LogLog.Depth
