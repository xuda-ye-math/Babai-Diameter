import BabaiDiameter.LogLog.FrozenRepresentative

/-! Minimal invariant subgroups convert a nontrivial motion to a prescribed
difference. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
variable {M I G : Type} [AddCommGroup M]

def invariant (a : G → M →+ M) (V : AddSubgroup M) : Prop :=
  (∃ z ∈ V, z ≠ 0) ∧ ∀ g, ∀ z ∈ V, a g z ∈ V

theorem minimal [Finite M] [Nontrivial M] (a : G → M →+ M)
    (comm : ∀ g k x, a g (a k x) = a k (a g x)) :
    ∃ z : M, z ≠ 0 ∧ ∀ u, a u z ≠ z → ∃ y, a u y - y = z := by
  let S := {V : AddSubgroup M | invariant a V}
  obtain ⟨x,nx⟩ := exists_ne (0:M)
  have top : (⊤ : AddSubgroup M) ∈ S := ⟨⟨x,by trivial,nx⟩,fun _ _ _ => trivial⟩
  obtain ⟨V,hV,least⟩ := Set.exists_min_image S (fun U => Nat.card U) S.toFinite ⟨⊤,top⟩
  obtain ⟨⟨z,hz,nz⟩,stable⟩ := hV
  refine ⟨z,nz,?_⟩
  intro u moves
  let F := a u - AddMonoidHom.id M
  have nonzero : F z ≠ 0 := sub_ne_zero.mpr moves
  have inv : V.map F ∈ S := by
    refine ⟨⟨F z,AddSubgroup.mem_map.mpr ⟨z,hz,rfl⟩,nonzero⟩,?_⟩
    intro g y hy
    obtain ⟨t,ht,rfl⟩ := AddSubgroup.mem_map.mp hy
    refine AddSubgroup.mem_map.mpr ⟨a g t,stable g t ht,?_⟩
    change a u (a g t) - a g t = a g (a u t - t)
    rw [map_sub,comm]
  have le : V.map F ≤ V := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := AddSubgroup.mem_map.mp hy
    exact V.sub_mem (stable u t ht) ht
  have eq : V.map F = V := le.eq_or_lt.resolve_right fun lt =>
    (not_lt_of_ge (least _ inv)) (AddSubgroup.card_lt_of_lt lt)
  obtain ⟨y,_,e⟩ := AddSubgroup.mem_map.mp (show z ∈ V.map F by rw [eq]; exact hz)
  exact ⟨y,e⟩

variable {a : FreeGroup I → M →+ M}
    (act : ∀ x u v, a (u*v) x = a v (a u x)) (one : ∀ x, a 1 x = x)

include act one in
theorem fixed {z : M} (base : ∀ i, a (FreeGroup.of i) z = z) : ∀ u, a u z = z := by
  intro u
  induction u using FreeGroup.induction_on with
  | one => exact one _
  | of i => exact base i
  | inv_of i ih =>
    have e := act z (FreeGroup.of i) (FreeGroup.of i)⁻¹
    rwa [mul_inv_cancel,one,ih,eq_comm] at e
  | mul x y hx hy => rw [act,hx,hy]

include act one in
theorem move_pair {s u : FreeGroup I} {z : M} (ne : a s z ≠ z) :
    a u z ≠ z ∨ a (u⁻¹*s) z ≠ z := by
  by_cases h : a u z = z
  · right
    have e := act z u u⁻¹
    rw [mul_inv_cancel,one,h] at e
    rwa [act,← e]
  · exact .inl h

end BabaiDiameter.LogLog.Frozen
