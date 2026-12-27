import BabaiDiameter.Sections.Simple
import BabaiDiameter.Phases.Support
import BabaiDiameter.Lifts.Invisible

/-! An exact short action either detects a simple quotient or has short lifts in its kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Real Blocks Phases Vtlean.NonVN
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

variable [Finite G] [Finite P] [Finite L]

omit [Finite L] in
theorem size (a : ∀ z : P, ∃ x ∈ S, q x = z) (small : log (Nat.card G) ≤ X) :
    log (Nat.card P) ≤ X := by
  have onto : Function.Surjective q := fun z => (a z).imp fun _ h => h.2
  exact (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_surjective q onto))).trans small

theorem dichotomy [IsSimpleGroup P] [Group.IsSolvable q.ker]
    (na : ¬ IsMulCommutative P) (r : Regime k X) (small : log (Nat.card G) ≤ X)
    (e : Lifts.Exact S (Length.stretch X ^ 40) ψ)
    (a : ∀ z : P, ∃ x ∈ S, q x = z)
    (bound : log (Nat.card L) ≤ Length.stretch X ^ 10) :
    (∃ A : Subgroup L, ∃ f : A →* P, Function.Surjective f) ∨
    ∀ z : P, ∃ x ∈ ball S (Length.stretch X ^ 10), q x = z ∧ ψ x = 1 := by
  obtain ⟨N,n,β,d⟩ := e.detect a small bound (Length.scale_large r) (Length.scale_le r)
    (Length.scale_cost r)
  rcases Sections.inj_or_zero β with inj|zero
  · let b := MulEquiv.ofBijective β ⟨inj,d.onto⟩
    exact .inl ⟨_,b.symm.toMonoidHom.comp (QuotientGroup.mk' N),
      b.symm.surjective.comp (QuotientGroup.mk'_surjective N)⟩
  · have := Sections.perfect na
    have p := d.invisible e a (size a small) (Length.scale_large r) (Length.scale_le r)
      (Length.scale_cost r) ⊤ (fun x _ => MonoidHom.mem_ker.mpr (zero x))
    exact .inr fun z => p z (Subgroup.mem_top z)

end BabaiDiameter.Detection
