import BabaiDiameter.Coordinates.Act

/-! An inner action on a quotient coordinate also acts by conjugation on the corresponding factor. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] {i j : ι}
  {δ : H →* MulAut (∀ i, T i)} {w : ∀ i, T i}

variable [DecidableEq ι]

theorem onto (T : ι → Type*) [∀ i, Group (T i)] (i : ι) :
    Function.Surjective (Pi.evalMonoidHom T i) :=
  fun x => ⟨Pi.mulSingle i x,Pi.mulSingle_eq_same i x⟩

theorem commute (m : w i = 1) (z : T i) : w * Pi.mulSingle i z = Pi.mulSingle i z * w := by
  funext j
  by_cases h : j = i
  · subst j; simp [m]
  · simp [Pi.mulSingle_eq_of_ne h]

omit [DecidableEq ι] in
theorem Inner.eval {z : T i} (p : Inner δ (Pi.evalMonoidHom T i) a z)
    (w : ∀ i, T i) : δ a w i = z*w i*z⁻¹ := p w

theorem Inner.single [∀ i, IsSimpleGroup (T i)] (na : ∀ i, ¬ IsMulCommutative (T i))
    {z : T i} (p : Inner δ (Pi.evalMonoidHom T i) a z) (y : T i) :
    δ a (Pi.mulSingle i y) = Pi.mulSingle i (z*y*z⁻¹) := by
  funext j
  by_cases e : j = i
  · subst j; rw [p.eval,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne e]
  apply Subgroup.mem_bot.mp
  rw [← Sections.centerless (na j)]
  apply Subgroup.mem_center_iff.mpr
  intro u
  have l : δ a⁻¹ (Pi.mulSingle j u) i = 1 := by
    rw [p.inv.eval,Pi.mulSingle_eq_of_ne (Ne.symm e),mul_one,mul_inv_cancel]
  have t := congrArg (δ a) (commute l y)
  rw [map_mul,map_mul,← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one,
    MulAut.one_apply] at t
  simpa only [Pi.mul_apply,Pi.mulSingle_eq_same] using congrFun t j

end BabaiDiameter.Coordinates
