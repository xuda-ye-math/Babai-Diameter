import BabaiDiameter.Length.Layers

/-! A kernel has short generators when all quotient elements have short lifts. -/
set_option autoImplicit false
namespace BabaiDiameter.Lifts
open Subgroup Real Layers
open scoped commutatorElement
variable {G H P L : Type*} [Group G] [Group H] [Group P] [Group L]

variable {B : BallSystem G} {s X : ℝ} {S : Finset G} {q : G →* P}

def Lift (B : BallSystem G) (s : ℝ) (q : G →* P) : Prop :=
  ∀ z : P, ∃ g ∈ B.sets s, q g = z

theorem Lift.onto (a : Lift B s q) : Function.Surjective q := by
  intro z
  obtain ⟨g,_,e⟩ := a z
  exact ⟨g,e⟩

theorem Lift.mono (a : Lift B s q) {t : ℝ} (le : s ≤ t) : Lift B t q := by
  intro z
  obtain ⟨g,h,e⟩ := a z
  exact ⟨g,B.mono le h,e⟩

theorem Lift.controlled (a : Lift B s q) (gen : Generating B S s X) :
    Controlled B (3*s) q.ker := by
  let T := {x : G | x ∈ B.sets (3*s) ∧ q x = 1}
  refine ⟨T,le_antisymm ((closure_le _).mpr (fun _ h => MonoidHom.mem_ker.mpr h.2)) ?_,
    fun _ h => h.1⟩
  have nn := gen.pos
  have step (g : G) (hg : g ∈ B.sets s) (x : G) (hx : x ∈ B.sets s)
      (y : G) (hy : y ∈ B.sets s) (eq : q x * q g = q y) : x*g*y⁻¹ ∈ closure T := by
    apply Subgroup.subset_closure
    exact ⟨B.mono (by linarith : s+s+s ≤ 3*s)
      (B.mul (by positivity) nn (B.mul nn nn hx hg) (B.inv hy)),
      by rw [map_mul,map_mul,map_inv,eq,mul_inv_cancel]⟩
  let R := fun g : G => ∀ x ∈ B.sets s, ∀ y ∈ B.sets s,
    q x * q g = q y → x*g*y⁻¹ ∈ closure T
  have all (g : G) : R g := by
    have mem : g ∈ closure (S : Set G) := gen.gen.symm ▸ Subgroup.mem_top _
    induction mem using Subgroup.closure_induction with
    | mem b hb => exact step b (gen.short hb)
    | one => exact step _ (B.one nn)
    | mul b c _ _ hb hc =>
      intro x hx y hy eq
      obtain ⟨z,hz,e⟩ := a (q x*q b)
      have k := (closure T).mul_mem (hb x hx z hz e.symm)
        (hc z hz y hy (by rw [e,mul_assoc,← map_mul,eq]))
      simpa only [mul_assoc,inv_mul_cancel_left] using k
    | inv b _ hb =>
      intro x hx y hy eq
      have k := (closure T).inv_mem (hb y hy x hx (by
        rw [← eq,map_inv,inv_mul_cancel_right]))
      simpa only [mul_inv_rev,inv_inv,mul_assoc] using k
  intro g hg
  simpa using all g 1 (B.one nn) 1 (B.one nn) (by rw [MonoidHom.mem_ker.mp hg,mul_one])

end BabaiDiameter.Lifts
