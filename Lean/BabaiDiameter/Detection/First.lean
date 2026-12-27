import BabaiDiameter.Detection.Dichotomy
import BabaiDiameter.Detection.Limits

/-! The block action detects the simple group or supplies short lifts with fixed blocks. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch
variable {I J : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  {e : I → J} {D : Subgroup G} {π : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G} [DecidableEq J]

variable [Fintype J] [Finite P] [Finite G] [IsSimpleGroup P] [Group.IsSolvable q.ker]
  (r : Regime k X) (na : ¬ IsMulCommutative P)
  (h : Columns.Setting V s (Length.stretch X) D M e π χ)
  (small : log (Nat.card G) ≤ X)
  (a : ∀ z : P, ∃ x ∈ S, q x = z)

include h r na small a

theorem first (sub : S ⊆ V.sets s) :
    Sections.Degree P (2*Fintype.card I^2) ∨
    ∃ A : Finset G, (∀ z : P, ∃ x ∈ A, q x = z) ∧
      ∀ x ∈ A, Fixed V s (Length.stretch X) π 10 x := by
  classical
  have u := h.toSystem.toAction
  rcases dichotomy na r small (u.exactOn sub) a (perm_size h) with ⟨L,f,b⟩|l
  · left
    apply (Sections.of_permutation J f b).mono
    rw [Nat.card_eq_fintype_card]
    have t := card h
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card I)]
  · right
    let A := (ball S (Length.stretch X^10)).filter (fun x => π x = 1)
    refine ⟨A,fun z => ?_,fun x hx => ?_⟩
    · obtain ⟨x,hx,e,t⟩ := l z
      exact ⟨x,Finset.mem_filter.mpr ⟨hx,t⟩,e⟩
    · obtain ⟨m,t⟩ := Finset.mem_filter.mp hx
      have p := V.words h.chart.start (pow_nonneg h.chart.Ypos.le 10) sub m
      rw [mul_comm] at p
      exact ⟨p,t⟩

end BabaiDiameter.Detection
