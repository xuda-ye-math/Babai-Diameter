import BabaiDiameter.PrimitiveAction.Factors

/-! A common semisimple action for both cases of a finite faithful primitive action. -/
set_option autoImplicit false
namespace BabaiDiameter.PrimitiveAction
open Subgroup Layers Retention FactorAction
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {A B M P : Subgroup G} {V : BallSystem G} {S : Finset G}
  {X Y Z R t s : ℝ}

universe u
theorem structure_of_maximal {L : Type u} [Group L] [Finite L] {D : Subgroup L}
    (m : IsCoatom D) (core : D.normalCore = ⊥) :
    ∃ (ι : Type u) (_ : Finite ι) (T : ι → Type u) (_ : ∀ i, Group (T i))
      (_ : ∀ i, Finite (T i)) (_ : ∀ i, IsSimpleGroup (T i))
      (q : L →* MulAut (∀ i, T i)),
      (∀ i, ¬ IsMulCommutative (T i)) ∧ inn (∀ i, T i) ≤ q.range ∧
      (Group.IsSolvable q.ker ∨ Nat.card q.ker ≤ D.index) ∧
      log (Nat.card (∀ i, T i)) ≤ log (Nat.card L) ∧
      (Nat.card ι:ℝ) ≤ 20 * log D.index^2 ∧
      ∀ i, Sections.Degree (T i) D.index ∨ log (Nat.card (T i)) ≤ 4 * log D.index^2 := by
  have nz : (⊤ : Subgroup L) ≠ ⊥ := fun h => m.1 (top_unique (h.le.trans bot_le))
  obtain ⟨M,a,_⟩ := Socle.exists_in nz
  have n := a.normal
  have gen := supplement m core a.nonzero
  by_cases ab : IsMulCommutative M
  · have low := abelian m gen core ab
    obtain ⟨I,f,T,g,r,b,q,na,h,s,v⟩ := Socle.representation L
    refine ⟨I,f,T,g,r,b,q,na,h,.inl s,v,?_,fun i => .inr (Socle.each_size (v.trans low) i)⟩
    linarith only [Socle.number (v.trans low),sq_nonneg (log D.index)]
  obtain ⟨I,f,T,g,r,b,na,⟨e⟩⟩ := Socle.split_minimal a ab
  obtain ⟨t,d⟩ := factors na e gen core
  refine ⟨I,f,T,g,r,b,Socle.action e,na,Socle.contains e,.inr ?_,?_,t,fun i => .inl (d i)⟩
  · rw [Socle.ker_action]
    exact centralizer_size gen core
  · rw [Nat.card_congr e.toEquiv]
    exact restrict_size _ le_rfl

end BabaiDiameter.PrimitiveAction
