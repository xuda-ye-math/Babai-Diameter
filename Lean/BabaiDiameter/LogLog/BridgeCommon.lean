import BabaiDiameter.LogLog.BridgeResidual

/-! The inner projection also solves the projection inequality on
every intermediate body. This proves agreement without choosing
a decomposition into exposed faces. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Frame
variable {G : Type} [Group G] [Fintype G] {d : ℕ} (s : Frame G d)
  {σ ε t : ℝ} {y z : E d}

def Intermediate (P : Body d) :=
  s.core.carrier ⊆ P.carrier ∧ P.carrier ⊆ s.orbit.hull (s.N.L+3*s.N.T)

theorem K_intermediate : s.Intermediate s.K := by
  exact ⟨s.orbit.hull_mono (show s.N.L/2 ≤ s.N.L by linarith only [s.N.Lp]),
    s.orbit.hull_mono (show s.N.L ≤ s.N.L+3*s.N.T by linarith only [s.N.Tp])⟩

theorem normal_on_hull (into : s.orbit.Cover) (h : s.Admissible σ ε t)
    (hy : ‖y-s.orbit.p‖ ≤ 3*s.N.A*s.N.T) (hz : z ∈ s.orbit.good) :
    let v := s.core.V s.N.c (y+√t • z)
    ∀ q ∈ s.orbit.hull (s.N.L+3*s.N.T), ⟪s.N.c • (y+√t • z)-v,q-v⟫ ≤ 0 := by
  intro v
  let r := s.N.c • (y+√t • z)-v
  have a : ∀ q ∈ s.core.carrier, ⟪r,q-v⟫ ≤ 0 := s.core.proj_ineq _
  have cv : Convex ℝ {x | ⟪r,x-v⟫ ≤ 0} := by
    intro u hu w hw i j hi hj hij
    change ⟪r,i • u+j • w-v⟫ ≤ 0
    rw [show i • u+j • w-v = i • (u-v)+j • (w-v) by
      rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hij,one_smul],
      inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hi hu)
      (mul_nonpos_of_nonneg_of_nonpos hj hw)
  suffices s.orbit.hull (s.N.L+3*s.N.T) ⊆ {q | ⟪r,q-v⟫ ≤ 0} from fun _ hq => this hq
  apply s.orbit.hull_min cv
  intro g hg
  by_cases k : ‖s.orbit.b g‖ ≤ s.N.L/2
  · exact a _ (s.orbit.hull_gen (r:=s.N.L/2) k)
  · change ⟪r,s.orbit.U g s.orbit.p-v⟫ ≤ 0
    rw [show s.orbit.U g s.orbit.p-v = s.orbit.b g+(s.orbit.p-v) by
      unfold Orbit.b; abel,inner_add_right]
    exact add_nonpos (s.far_residual into h hy hz hg (not_le.mp k)).le (a _ s.core_center)

theorem V_core (into : s.orbit.Cover) (h : s.Admissible σ ε t)
    (hy : ‖y-s.orbit.p‖ ≤ 3*s.N.A*s.N.T) (hz : z ∈ s.orbit.good)
    {P : Body d} (ip : s.Intermediate P) :
    P.V s.N.c (y+√t • z) = s.core.V s.N.c (y+√t • z) :=
  (P.proj_eq_iff _ _).mpr ⟨ip.1 (s.core.V_mem _ _),
    fun q hq => s.normal_on_hull into h hy hz q (ip.2 hq)⟩

theorem V_distance {P : Body d} (ip : s.Intermediate P) (x : E d) :
    ‖s.K.V s.N.c x - P.V s.N.c x‖ ≤ 4*s.N.L := by
  have a := s.orbit.hull_norm (r:=s.N.L) (s.K.V_mem s.N.c x)
  have b := s.orbit.hull_norm (ip.2 (P.V_mem s.N.c x))
  apply (norm_sub_le_norm_sub_add_norm_sub _ s.orbit.p _).trans
  rw [norm_sub_rev s.orbit.p]
  linarith only [a,b,s.N.length,s.N.Tp]

end Frame

end BabaiDiameter.LogLog.Bridge
