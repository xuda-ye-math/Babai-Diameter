import BabaiDiameter.LogLog.FrozenPairBall

/-! The two coordinates of a lift through free generators agree on the
prescribed word window. Only the first coordinate is global. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN
open scoped Classical

variable {G F I : Type} [Group G] [Group F] {V : BallSystem G} {H : Subgroup G}
  {D : Finset H} {α : H →* F} {π : H → Equiv.Perm I} {Z : ℕ}
  {n : ℕ} {N : Subgroup (F × Equiv.Perm I)}
  {x : Fin n → H} {y : Fin n → N}

def signed {A : Type} [Group A] (x : Fin n → A) (a : Fin n × Bool) : A :=
  bif a.2 then x a.1 else (x a.1)⁻¹

theorem free_product {A : Type} [Group A] (x : Fin n → A) (u : FreeGroup (Fin n)) :
    FreeGroup.lift x u = (u.toWord.map (signed x)).prod := by
  have eq : FreeGroup.lift x (FreeGroup.mk u.toWord) = (u.toWord.map (signed x)).prod :=
    FreeGroup.lift_mk
  rwa [FreeGroup.mk_toWord] at eq

theorem signed_bound {s : ℝ} (small : ∀ i, (x i).val ∈ V.sets s) (i : Fin n × Bool) :
    (signed x i).val ∈ V.sets s := by
  rcases i with ⟨i,_ | _⟩
  · exact V.inv (small i)
  · exact small i

theorem lift_length {s : ℝ} (pos : 0 ≤ s) (small : ∀ i, (x i).val ∈ V.sets s)
    (u : FreeGroup (Fin n)) : (FreeGroup.lift x u).val ∈ V.sets (s*u.toWord.length) := by
  rw [free_product]
  have mem (z : H) (hz : z ∈ u.toWord.map (signed x)) : z.val ∈ V.sets s := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact signed_bound small _
  simpa only [List.length_map] using product_cost pos _ mem

theorem Compatible.lift_value (a : Compatible V Z α π) (large : 10^10 ≤ Z)
    (small : ∀ i, (x i).val ∈ V.sets (2*(Z:ℝ)^16))
    (lift : ∀ i, pair α π (x i) = (y i).val)
    (u : FreeGroup (Fin n)) (len : u.toWord.length ≤ Z^80) :
    pair α π (FreeGroup.lift x u) = (FreeGroup.lift y u).val := by
  have len' : (u.toWord.length:ℝ) ≤ (Z:ℝ)^80 := by exact_mod_cast len
  have room := (mul_le_mul_of_nonneg_left len' (by positivity : 0 ≤ 2*(Z:ℝ)^16)).trans
    (scale_bounds large).2.2
  have fit : 2*(Z:ℝ)^16 ≤ (Z:ℝ)^390 := by
    apply le_trans _ (scale_bounds large).2.1
    linarith only [show 0 ≤ (Z:ℝ)^16 by positivity]
  have mem (z : H) (hz : z ∈ u.toWord.map (signed x)) : z.val ∈ V.sets (2*(Z:ℝ)^16) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact signed_bound small _
  have eq : (pair α π) ∘ signed x = N.subtype ∘ signed y := by
    funext i
    rcases i with ⟨i,_ | _⟩
    · change pair α π (x i)⁻¹ = ((y i).val)⁻¹
      rw [a.inv_pair (show InWindow V Z (x i) from V.mono fit (small i)),lift]
    · exact lift i
  change pair α π (FreeGroup.lift x u) = N.subtype (FreeGroup.lift y u)
  have room' : 2*(Z:ℝ)^16*(u.toWord.map (signed x)).length ≤ (Z:ℝ)^390 := by
    rw [List.length_map]
    exact room
  have prod := a.product (s:=2*(Z:ℝ)^16) (by positivity) _ mem room'
  rw [free_product,free_product,prod,
    map_list_prod,List.map_map,List.map_map,eq]

theorem lift_range (lift : ∀ i, pair α π (x i) = (y i).val)
    (onto : Function.Surjective (FreeGroup.lift y)) :
    (α.comp (FreeGroup.lift x)).range = N.map (MonoidHom.fst F (Equiv.Perm I)) := by
  let q := MonoidHom.fst F (Equiv.Perm I)
  have eq : α.comp (FreeGroup.lift x) = q.comp (N.subtype.comp (FreeGroup.lift y)) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact congrArg Prod.fst (lift i)
  rw [eq,MonoidHom.range_comp,MonoidHom.range_comp,MonoidHom.range_eq_top.mpr onto,
    Subgroup.map_top,Subgroup.range_subtype]

end BabaiDiameter.LogLog.Frozen
