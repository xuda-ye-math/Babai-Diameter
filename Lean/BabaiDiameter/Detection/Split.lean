import BabaiDiameter.Detection.Visible

/-! A local action splits a product into detected factors and factors with invisible lifts. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch
open Sections
variable {ι : Type*} {T : ι → Type*} [∀ i, Group (T i)]
  [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {f : G →* (∀ i, T i)} [Finite G] [Group.IsSolvable f.ker]

theorem split [Finite L] (na : ∀ i, ¬ IsMulCommutative (T i))
    (r : Regime k X) (small : log (Nat.card G) ≤ X)
    (e : Lifts.Exact S (Length.stretch X ^ 40) ψ) (a : ∀ z, ∃ x ∈ S, f x = z)
    (bound : log (Nat.card L) ≤ Length.stretch X^10)
    {test : L → Prop} (ok : ∀ x ∈ ball S (Length.stretch X^10), test (ψ x)) :
    ∃ J : Set ι, Visible (fun i : (Jᶜ : Set ι) => T i) (Lifts.second S ψ).range
      (Length.total X) test ∧
    ∀ z ∈ block T J, ∃ x ∈ ball S (Length.stretch X^10), f x = z ∧ ψ x = 1 := by
  obtain ⟨N,n,β,d⟩ := e.detect a small bound (Length.scale_large r) (Length.scale_le r)
    (Length.scale_cost r)
  obtain ⟨J,ker,b,be⟩ := Sections.split na d.onto
  let δ := b.toMonoidHom.comp (QuotientGroup.mk' N)
  have ek : δ.ker = N := by
    ext u
    rw [MonoidHom.mem_ker]
    exact (map_eq_one_iff b b.injective).trans (QuotientGroup.eq_one_iff _)
  let p := (project T Jᶜ).comp f
  have a' : ∀ z, ∃ x ∈ S, p x = z := by
    intro z
    obtain ⟨v,rfl⟩ := project_onto (T:=T) (J:=Jᶜ) z
    obtain ⟨x,hx,rfl⟩ := a v
    exact ⟨x,hx,rfl⟩
  have := block_perfect na J
  refine ⟨J,⟨δ,b.surjective.comp (QuotientGroup.mk'_surjective N),by rw [ek,d.endAt],?_⟩,
    d.invisible e a (size a small) (Length.scale_large r) (Length.scale_le r)
      (Length.scale_cost r) _ (by rw [ker])⟩
  intro i
  have eq (g) : p (Lifts.first S ψ g) = δ ((Lifts.second S ψ).rangeRestrict g) :=
    (be _).symm.trans (congrArg b (d.equal g))
  obtain ⟨u,m,x,hx,t⟩ := active (p:=p) (δ:=δ) (fun i : (Jᶜ : Set ι) => na i.val) r e a' small eq i
  exact ⟨u,m,t ▸ ok x hx⟩

end BabaiDiameter.Detection
