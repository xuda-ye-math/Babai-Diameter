import BabaiDiameter.InnerKernel.Kill

/-! Removing a small residual kernel by Schreier generation and a soluble one by derived layers. -/
set_option autoImplicit false
namespace BabaiDiameter.InnerKernel
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}
open FactorAction Retention
variable {δ : G →* MulAut H}
variable [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

variable [Finite G] [Finite H] {f : G →* H} {D : Subgroup H}

theorem small (g : Generating V S s X) (l : P ≤ f.ker)
    (h : Hold V t P (D.comap f)) (tn : 0 ≤ t)
    (le : (Nat.card D:ℝ) ≤ Y) : Hold V (3*(Y*t)) P f.ker := by
  obtain ⟨W,n,u,b,c⟩ := h
  let : Fintype W := Fintype.ofFinite _
  let a := f.comp W.subtype
  have i : a.range ≤ D := by
    rintro _ ⟨x,rfl⟩
    exact b x.property
  have cost : (a.ker.index:ℝ) ≤ Y := by
    rw [index_ker]
    exact (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective i))).trans le
  have m := outside (schreier a.ker (restrict_gen c tn g.size))
  change Controlled V _ ((f.ker.subgroupOf W).map W.subtype) at m
  rw [subgroupOf_map_subtype] at m
  exact ⟨_,inferInstance,le_inf l u,inf_le_left,
    m.mono (by linarith only [mul_le_mul_of_nonneg_right cost tn])⟩

omit [Finite G] in
theorem persist (l : P ≤ A) (p : ⁅P,P⁆ = P) (n : ℕ) : P ≤ Layers.term A n := by
  induction n with
  | zero => exact l
  | succ n ih => exact p.ge.trans (commutator_mono ih ih)

theorem soluble [Group.IsSolvable D] (g : Generating V S s X)
    (sz : log (Nat.card H) ≤ X) (big : 1 ≤ X) (hi : 2 ≤ log X)
    (p : ⁅P,P⁆ = P) (h : Hold V t P (D.comap f)) (tn : 0 ≤ t) :
    Hold V (Length.stretch X * (t+6*X*s)) P f.ker := by
  obtain ⟨W,n,u,b,c⟩ := h
  have j : W.map f ≤ D := map_le_iff_le_comap.mpr b
  have m : Layers.term W (Length.total X) ≤ f.ker := by
    rw [← Subgroup.map_eq_bot_iff,Layers.map]
    exact bot_unique ((Layers.mono j _).trans (Length.end_subgroup sz D).le)
  refine ⟨_,inferInstance,persist u p _,m,g.bound tn c le_rfl ?_⟩
  have en := overhead_nn (X:=X) g.pos
  exact mul_le_mul (Length.polynomial big hi) (add_le_add_right (overhead_le g.pos big) _)
    (by positivity) (by unfold Length.stretch; positivity)

end BabaiDiameter.InnerKernel
