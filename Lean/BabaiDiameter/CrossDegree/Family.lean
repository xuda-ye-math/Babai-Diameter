import BabaiDiameter.CrossDegree.Degree

/-! A common subgroup of translations separates all pairwise differences by trace. -/
set_option autoImplicit false
namespace BabaiDiameter.CrossDegree
open Module LinearMap
open scoped commutatorElement
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : G →* Module.End ℂ V}

theorem family {d : ℕ} (h : Sections.Degree G d)
    {A Z : Type*} [Finite A] [Group Z] [Finite Z] [Nontrivial Z]
    (z : Z →* G) (faith : Function.Injective z) (f : A → G)
    (move : ∀ i j, i ≠ j → ∀ k, IsConj ((f i)⁻¹ * f j) (z k * ((f i)⁻¹ * f j))) :
    Nat.card A ≤ d^2 := by
  let := Fintype.ofFinite Z
  let := Fintype.ofFinite A
  obtain ⟨m,_,le,σ,inj⟩ := of_degree h
  obtain ⟨k,neq⟩ := nontrivial (ρ:=σ.comp z) (inj.comp faith)
  have t := independent σ (z:=z k) neq f (fun i j ne => move i j ne k)
  rw [Module.finrank_pi,Fintype.card_fin] at t
  rw [Nat.card_eq_fintype_card]
  exact t.trans (Nat.pow_le_pow_left le 2)

theorem additive {K : Type*} [AddCommGroup K] (z : K → G)
    (add : ∀ r s, z (r+s) = z r * z s) (faith : ∀ r, z r = 1 → r = 0) :
    ∃ u : Multiplicative K →* G, Function.Injective u ∧ ∀ r, u r = z r.toAdd := by
  have zero : z 0 = 1 := by simpa using (mul_left_cancel (show z 0*z 0 = z 0*1 by
    rw [← add,add_zero,mul_one]))
  let u : Multiplicative K →* G :=
    { toFun := fun a => z a.toAdd
      map_one' := zero
      map_mul' := fun a b => add _ _ }
  refine ⟨u,?_,fun r => rfl⟩
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  exact Subgroup.mem_bot.mpr (Multiplicative.toAdd.injective
    (faith x.toAdd (MonoidHom.mem_ker.mp hx)))

end BabaiDiameter.CrossDegree
