import BabaiDiameter.Coordinates.Faithful

/-! The relation between a source coordinate and its destination under an automorphism. -/
set_option autoImplicit false
namespace BabaiDiameter.FactorAction
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}
variable {T : ι → Type*} [∀ i, Group (T i)] {i j k : ι}
  {q : G →* MulAut (∀ i, T i)} {u v : ∀ i, T i} {f g : MulAut (∀ i, T i)}

def Route (f : MulAut (∀ i, T i)) (i j : ι) : Prop :=
  ∀ u, f u j = 1 ↔ u i = 1

theorem Route.one (T : ι → Type*) [∀ i, Group (T i)] (i : ι) : Route (T:=T) 1 i i :=
  fun _ => Iff.rfl

theorem Route.inv (a : Route f i j) : Route f⁻¹ j i := by
  intro u
  simpa only [MulAut.apply_inv_self] using (a (f⁻¹ u)).symm

theorem Route.mul (a : Route f j k) (b : Route g i j) : Route (f*g) i k :=
  fun u => (a (g u)).trans (b u)

theorem Route.ext (a : Route f i j) (e : u i = v i) : f u j = f v j := by
  have h := (a (u⁻¹*v)).mpr (by simp [e])
  simpa only [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,inv_mul_eq_one] using h

theorem Route.conj (u : ∀ i, T i) (i : ι) : Route (MulAut.conj u) i i := by
  intro v
  simp [MulAut.conj_apply]

variable [∀ i, IsSimpleGroup (T i)]

theorem Route.unique (a : Route f i j) (b : Route f i k) : j = k := by
  classical
  by_contra ne
  obtain ⟨z,hz⟩ := exists_ne (1:T j)
  have e := (a.inv (Pi.mulSingle j z)).mp
    ((b.inv (Pi.mulSingle j z)).mpr (Pi.mulSingle_eq_of_ne (Ne.symm ne) z))
  exact hz ((Pi.mulSingle_eq_same j z).symm.trans e)

end BabaiDiameter.FactorAction
