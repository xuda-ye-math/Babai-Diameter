import BabaiDiameter.Detection.Restriction

/-! Restricting a lifted quotient to an embedded group preserves solubility of its kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.Packing
open Subgroup Real
variable {G H ι : Type*} [Group G] [Group H] {n m d : ℕ}
  {T : ι → Type*} [∀ i, Group (T i)] {f : G →* (∀ i, T i)}
  {F : BallSystem G} {s Y X k b C : ℝ}

variable {P : Type*} [Group P] {q : G →* P} {a : H →* P}

noncomputable def pull (q : G →* P) (inj : Function.Injective a) :
    a.range.comap q →* H :=
  (MonoidHom.ofInjective inj).symm.toMonoidHom.comp (q.subgroupComap a.range)

theorem pull_eq (inj : Function.Injective a) (x : a.range.comap q) :
    a (pull q inj x) = q x :=
  congrArg a.range.subtype ((MonoidHom.ofInjective inj).apply_symm_apply (q.subgroupComap a.range x))

theorem kernel [Group.IsSolvable q.ker] (inj : Function.Injective a) :
    Group.IsSolvable (pull q inj).ker := by
  apply Detection.soluble (q:=q)
  intro x e
  rw [← pull_eq inj x,e,map_one]

theorem lift [Fintype (a.range.comap q)] (inj : Function.Injective a)
    (l : Lifts.Lift F s q) : Lifts.Lift (F.restrict (a.range.comap q)) s (pull q inj) := by
  intro y
  obtain ⟨x,hx,t⟩ := l (a y)
  have m : x ∈ a.range.comap q := ⟨y,t.symm⟩
  refine ⟨⟨x,m⟩,F.mem_restrict.mpr hx,inj ?_⟩
  rw [pull_eq]
  exact t

end BabaiDiameter.Packing
