import BabaiDiameter.Retention.Basic

/-! The cost of joining two constraints and normally closing a small set of witnesses. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

theorem overhead_le (sn : 0 ≤ s) (big : 1 ≤ X) : overhead s X ≤ 6*X*s := by
  have h : (⌈2*X⌉₊:ℝ) ≤ 3*X :=
    (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2*X)).le.trans (by linarith)
  unfold overhead
  linarith only [mul_le_mul_of_nonneg_right h sn]

variable [Finite G]
theorem normalize [B.Normal] (g : Generating V S s X)
    (c : Controlled V r A) (rn : 0 ≤ r) (p : P ≤ A) (b : A ≤ B) :
    Hold V (overhead s X + r) P B := by
  obtain ⟨T,rfl,h⟩ := c
  exact ⟨normalClosure T,inferInstance,p.trans ((closure_le _).mpr subset_normalClosure),
    normalClosure_le_normal (fun _ hx => b (subset_closure hx)),g.closure_cost rn h⟩

theorem join [A.Normal] [B.Normal] (g : Generating V S s X)
    (a : Controlled V r A) (b : Controlled V t B) (rn : 0 ≤ r) (tn : 0 ≤ t) :
    Controlled V (overhead s X + (2*r+2*t)) ⁅A,B⁆ := by
  obtain ⟨T,et,h⟩ := a
  obtain ⟨U,eu,k⟩ := b
  let J := {z : G | ∃ x ∈ T, ∃ y ∈ U, ⁅x,y⁆ = z}
  have eq : normalClosure J = ⁅A,B⁆ := by
    apply le_antisymm
    · apply normalClosure_le_normal
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact commutator_mem_commutator (et ▸ subset_closure hx) (eu ▸ subset_closure hy)
    · rw [← et,← eu]
      exact Layers.test fun x hx y hy => subset_normalClosure ⟨x,hx,y,hy,rfl⟩
  rw [← eq]
  apply g.closure_cost (by positivity)
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact V.commutator rn tn (h hx) (k hy)

theorem merge (g : Generating V S s X) (p : ⁅P,P⁆ = P)
    (a : Hold V r P A) (b : Hold V r P B) (rn : 0 ≤ r) (en : overhead s X ≤ r) :
    Hold V (8*r) P (A ⊓ B) := by
  obtain ⟨L,n,u,i,c⟩ := a
  obtain ⟨M,m,w,j,d⟩ := b
  exact ⟨⁅L,M⁆,inferInstance,p.ge.trans (commutator_mono u w),
    le_inf ((commutator_le_left L M).trans i) ((commutator_le_right L M).trans j),
    (join g c d rn rn).mono (by linarith)⟩

end BabaiDiameter.Retention
