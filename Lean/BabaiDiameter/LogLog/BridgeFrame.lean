import BabaiDiameter.LogLog.BridgeNumbers

/-! Orbit hulls at the chosen scale and at auxiliary comparison radii. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

variable {G : Type} [Group G] {d : ℕ}

namespace Orbit
variable (s : Orbit G d)

def hull (r : ℝ) := convexHull ℝ ((fun g => s.U g s.p) '' s.A r)

theorem hull_gen {r : ℝ} {g : G} (hg : g ∈ s.A r) : s.U g s.p ∈ s.hull r :=
  subset_convexHull ℝ _ ⟨g,hg,rfl⟩

theorem hull_center {r : ℝ} (hr : 0 ≤ r) : s.p ∈ s.hull r := by
  simpa only [s.U_one] using s.hull_gen (s.one_mem hr)

theorem hull_mono : Monotone s.hull :=
  fun _ _ h => convexHull_mono (image_mono (s.mono h))

theorem hull_min {r : ℝ} {H : Set (E d)} (h : Convex ℝ H)
    (test : ∀ g ∈ s.A r, s.U g s.p ∈ H) :
    s.hull r ⊆ H := by
  refine convexHull_min ?_ h
  rintro _ ⟨g,hg,rfl⟩
  exact test g hg

theorem hull_norm {r : ℝ} {x : E d} (hx : x ∈ s.hull r) : ‖x-s.p‖ ≤ r := by
  rw [← dist_eq_norm,← Metric.mem_closedBall]
  apply s.hull_min (convex_closedBall s.p r) _ hx
  intro g hg
  rw [Metric.mem_closedBall,dist_eq_norm]
  exact hg

def poly [Fintype G] (r : ℝ) (hr : 0 ≤ r) : Body d where
  carrier := s.hull r
  compact := ((s.A r).toFinite.image (fun g => s.U g s.p)).isCompact_convexHull ℝ
  convex := convex_convexHull _ _
  ne := ⟨s.p,s.hull_center hr⟩

end Orbit

structure Frame (G : Type) [Group G] (d : ℕ) where
  N : Scale
  U : G →* (E d ≃ₗᵢ[ℝ] E d)
  w : E d
  S : Finset G
  D : Finset G
  one : 1 ∈ S
  count : N.J = log (D.card:ℝ) - log (S.card:ℝ)
  small : ∀ h ∈ S, ‖U h w-w‖ ≤ N.ρ

namespace Frame
variable (s : Frame G d)

def orbit : Orbit G d where
  U := s.U
  w := s.w
  S := s.S
  D := s.D
  hn := Finset.card_pos.mpr ⟨1,s.one⟩
  one := s.one
  ρ := s.N.ρ
  T := s.N.T
  L := s.N.L
  Λ := s.N.Λ
  J := s.N.J
  R := s.N.R
  a := s.N.a
  ρp := s.N.ρp
  Tp := s.N.Tp
  Lp := s.N.Lp
  Λp := s.N.Λp
  Jp := s.N.Jp
  Rp := s.N.Rp
  ap := s.N.ap
  J_eq := s.count
  J_lower := s.N.entropy
  R_lower := by linarith only [s.N.R_large]
  length := by linarith only [s.N.length,s.N.Tp]
  tiny := s.N.tiny
  scale := s.N.scale
  slack := s.N.slack
  budget := s.N.budget
  small := s.small

def K [Fintype G] : Body d := s.orbit.poly s.N.L s.N.Lp.le

theorem center_mem [Fintype G] : s.orbit.p ∈ s.K.carrier := s.orbit.hull_center s.N.Lp.le

end Frame

end BabaiDiameter.LogLog.Bridge
