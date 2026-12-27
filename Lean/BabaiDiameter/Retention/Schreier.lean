import BabaiDiameter.Retention.Orbits

/-! Generating a subgroup at linear cost in its index, without a normality hypothesis. -/
set_option autoImplicit false
namespace BabaiDiameter.Retention
open Subgroup Layers
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H ι : Type*} [Group G] [Group H]
  {V : BallSystem G} {s t r X Y : ℝ} {S : Finset G}
  {P A B D N : Subgroup G}

theorem linear (D : Subgroup G) (g : Generating V S s X)
    (sm : s ≤ r) (rep : ∀ x : G, ∃ z ∈ V.sets r, z⁻¹ * x ∈ D) :
    Controlled V (3*r) D := by
  let T := {x : G | x ∈ V.sets (3*r) ∧ x ∈ D}
  refine ⟨T,le_antisymm ((closure_le _).mpr (fun _ h => h.2)) ?_,fun _ h => h.1⟩
  have rn := g.pos.trans sm
  let R := fun b : G => ∀ x ∈ V.sets r, ∀ y ∈ V.sets r,
    x⁻¹ * (b*y) ∈ D → x⁻¹ * (b*y) ∈ closure T
  have step (b : G) (hb : b ∈ V.sets r) : R b :=
    fun _ hx _ hy eq => subset_closure ⟨V.mono (by linarith : r+(r+r) ≤ 3*r)
      (V.mul rn (add_nonneg rn rn) (V.inv hx) (V.mul rn rn hb hy)),eq⟩
  have all (b : G) : R b := by
    have mem : b ∈ closure (S : Set G) := g.gen.symm ▸ Subgroup.mem_top _
    induction mem using Subgroup.closure_induction with
    | mem b h => exact step b (V.mono sm (g.short h))
    | one => exact step _ (V.one rn)
    | mul b c _ _ hb hc =>
      intro x hx y hy h
      obtain ⟨z,hz,e⟩ := rep (c*y)
      have a : x⁻¹ * (b*z) ∈ D := by
        convert D.mul_mem h (D.inv_mem e) using 1
        group
      simpa only [mul_assoc,mul_inv_cancel_left] using
        (closure T).mul_mem (hb _ hx _ hz a) (hc _ hz _ hy e)
    | inv b _ hb =>
      intro x hx y hy h
      have a : y⁻¹ * (b*x) ∈ D := by
        simpa only [mul_inv_rev,inv_inv,mul_assoc] using D.inv_mem h
      simpa only [mul_inv_rev,inv_inv,mul_assoc] using (closure T).inv_mem (hb _ hy _ hx a)
  intro b hb
  simpa using all b 1 (V.one rn) 1 (V.one rn) (by simpa using hb)

variable [Finite G]

theorem representatives (D : Subgroup G) (g : Generating V S s X) (x : G ⧸ D) :
    ∃ a ∈ V.sets (D.index*s), (a : G ⧸ D) = x := by
  rw [D.index_eq_card]
  obtain ⟨a,m,e⟩ := orbit g (↑(1:G) : G ⧸ D) x
  change (↑(a*1) : G ⧸ D) = x at e
  exact ⟨a,m,by simpa only [mul_one] using e⟩

theorem one_le_index (D : Subgroup G) : (1:ℝ) ≤ D.index := by
  exact_mod_cast (index_pos (H := D))

theorem schreier (D : Subgroup G) (g : Generating V S s X) :
    Controlled V (3*(D.index*s)) D := by
  apply linear D g (le_mul_of_one_le_left g.pos (one_le_index _))
  intro x
  obtain ⟨z,hz,e⟩ := representatives D g ↑x
  exact ⟨z,hz,QuotientGroup.eq.mp e⟩

end BabaiDiameter.Retention
