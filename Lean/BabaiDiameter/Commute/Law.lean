import BabaiDiameter.Components.Part
import BabaiDiameter.Floor.Dominate

/-! Support and atom bounds for a commutator of two independent samples. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix HS Real Moments Averaging
open scoped commutatorElement
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}
  {T : Tests V s R} {μ ν : Law G} {x y z : G}

noncomputable def commLaw (μ ν : Law G) := (μ.prod ν).map fun w => ⁅w.1,w.2⁆

theorem comm_swap (x y : G) : ⁅x,y⁆⁻¹ = ⁅y,x⁆ := by
  simp only [commutatorElement_def]
  group

theorem comm_key (h : ⁅x,y⁻¹⁆ = z) : y⁻¹*x*y = z⁻¹*x := by
  rw [← h,commutatorElement_def]
  group

theorem Tests.comm_mem (hx : x ∈ V.sets (6*T.r)) (hy : y ∈ V.sets (6*T.r)) :
    ⁅x,y⁆ ∈ V.sets (24*T.r) := by
  have hp : 0 ≤ 6*T.r := by linarith only [T.r_one]
  exact V.mono (by linarith : 2*(6*T.r)+2*(6*T.r) ≤ 24*T.r)
    (V.commutator hp hp hx hy)

theorem Tests.comm_support (left : μ.support ⊆ V.sets (6*T.r))
    (right : ν.support ⊆ V.sets (6*T.r)) :
    (commLaw μ ν).support ⊆ V.sets (24*T.r) := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Law.mem_support_map.mp hz
  obtain ⟨l,r⟩ := Law.mem_support_prod.mp hp
  exact Tests.comm_mem (left l) (right r)

theorem Tests.comm_fiber (hx : x ∈ V.sets (6*T.r)) (ne : x ≠ 1)
    (right : ν.support ⊆ V.sets (6*T.r)) (v : Diffuse ν s.atom) :
    ν.pr (fun y => ⁅x,y⁆ = z) ≤ s.τ*s.atom := by
  have hp : 0 ≤ 6*T.r := by linarith only [T.r_one]
  have h := T.toVolume.fiber hp (by linarith only [T.room,T.r_one]) (T.six_dom hx) ne
  have sub : (ν.map Inv.inv).support ⊆ V.sets (6*T.r) := by
    intro u hu
    obtain ⟨j,hj,rfl⟩ := Law.mem_support_map.mp hu
    exact V.inv (right hj)
  have le := h.probability sub (v.map inv_injective) (fun y => ⁅x,y⁻¹⁆ = z)
    (fun _ hu _ hw => (comm_key hu).trans (comm_key hw).symm)
  simpa only [Law.pr_map,inv_inv] using le

theorem Tests.comm_flat (left : μ.support ⊆ V.sets (6*T.r))
    (right : ν.support ⊆ V.sets (6*T.r)) (u : Diffuse μ s.atom) (v : Diffuse ν s.atom) :
    Diffuse (commLaw μ ν) s.small := by
  classical
  intro z
  rw [commLaw,Law.mass_map,Law.pr_prod]
  have le (x : G) (hx : x ∈ μ.support) :
      ν.pr (fun y => ⁅x,y⁆ = z) ≤ (if x=1 then 1 else 0) + s.τ*s.atom := by
    split
    · exact (ν.pr_le_one _).trans (le_add_of_nonneg_right (mul_nonneg s.τ_pos.le s.atom_pos.le))
    · next ne => rw [zero_add]; exact Tests.comm_fiber (left hx) ne right v
  apply le_trans (μ.ex_mono_support le)
  rw [Law.ex_add,Law.ex_const,← μ.pr_eq (fun x => x=1)]
  exact (add_le_add_left (u 1) _).trans s.commutator

end BabaiDiameter.Testing
