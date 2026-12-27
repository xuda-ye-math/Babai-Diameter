import BabaiDiameter.Detection.Generated
import BabaiDiameter.Detection.Restriction

/-! A simple section with short lifts has a faithful complex representation of small degree. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch

variable {I : Type*} [Fintype I] [DecidableEq I] {M : G → Matrix I I ℂ}
  [Finite G] (r : Regime k X) (small : log (Nat.card G) ≤ X)
  (h : Chart V s (Length.stretch X) M)

include r small h

theorem simple_section [Finite P] [IsSimpleGroup P] [Group.IsSolvable q.ker]
    (na : ¬ IsMulCommutative P) (a : Lifts.Lift V s q) :
    Sections.Degree P (2*Fintype.card I^2) := by
  let H := spanBall V s
  let : Fintype H := Fintype.ofFinite _
  have := soluble_restrict (q:=q) H
  exact generated r na (h.restrict H) (generates small h.start) (span_lift a)

open Sections
theorem each {ι : Type*} {T : ι → Type*} [∀ i, Group (T i)]
    {f : G →* (∀ i, T i)} [Group.IsSolvable f.ker]
    (a : Lifts.Lift V s f) (i : ι) [IsSimpleGroup (T i)] [Finite (T i)]
    (na : ¬ IsMulCommutative (T i)) :
    Degree (T i) (2*Fintype.card I^2) := by
  classical
  let H := (factor T i).comap f
  let : Fintype H := Fintype.ofFinite _
  let g := toFactor f H i
  have k : Group.IsSolvable g.ker := by
    apply soluble (q:=f)
    intro x e
    apply eval_injective i (show f x ∈ factor T i from x.2) (factor T i).one_mem
    rw [map_one]
    exact e
  apply simple_section r (smaller small H) (h.restrict H) (q:=g) na
  intro z
  obtain ⟨x,hx,e⟩ := a (Pi.mulSingle i z)
  have m : x ∈ H := by
    rw [show H = (factor T i).comap f from rfl,mem_comap,e]
    exact inject_mem (Set.mem_singleton i) z
  exact ⟨⟨x,m⟩,V.mem_restrict.mpr hx,show f x i = z by rw [e,Pi.mulSingle_eq_same]⟩

end BabaiDiameter.Detection
