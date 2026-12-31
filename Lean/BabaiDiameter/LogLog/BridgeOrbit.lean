import BabaiDiameter.LogLog.BridgeNearby

/-! Finite orthogonal orbit data at one comparison scale. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

structure Orbit (G : Type) [Group G] (d : ℕ) where
  U : G →* (E d ≃ₗᵢ[ℝ] E d)
  w : E d
  S : Finset G
  D : Finset G
  hn : 0 < S.card
  one : 1 ∈ S
  ρ : ℝ
  T : ℝ
  L : ℝ
  Λ : ℝ
  J : ℝ
  R : ℝ
  a : ℝ
  ρp : 0 < ρ
  Tp : 0 < T
  Lp : 0 < L
  Λp : 0 < Λ
  Jp : 0 < J
  Rp : 0 < R
  ap : 0 < a
  J_eq : J = log (D.card:ℝ) - log (S.card:ℝ)
  J_lower : log 2 ≤ J
  R_lower : 16 ≤ R
  length : 3*T ≤ L
  tiny : 4*ρ ≤ T
  scale : 100*√(J*R) ≤ a*T
  slack : 100*T*ρ ≤ Λ
  budget : 10*a^2*Λ ≤ J
  small : ∀ h ∈ S, ‖U h w-w‖ ≤ ρ

variable {G : Type} [Group G] {d : ℕ}

namespace Orbit
variable (s : Orbit G d)

def p := sampleMean (fun h => s.U h s.w) s.S
def b (g : G) := s.U g s.p - s.p
def A (r : ℝ) : Set G := {g | ‖s.b g‖ ≤ r}
def Cover : Prop := ∀ g ∈ s.A (s.L+3*s.T), ∀ h ∈ s.S, ∀ k ∈ s.S, g*h*k ∈ s.D
def points (i : ↥s.D) := s.U i.val s.w
def ZNoise := W s.points s.S.card
def region (r : ℝ) := {z | ∀ g ∈ s.A r, ⟪z,s.b g⟫ ≤ s.a*(‖s.b g‖^2+s.Λ)}

theorem pos : 0 < (s.S.card:ℝ) := by exact_mod_cast s.hn

theorem U_one (x : E d) : s.U 1 x = x := by rw [map_one]; rfl

theorem U_mul (g h : G) (x : E d) : s.U (g*h) x = s.U g (s.U h x) := by
  rw [map_mul]
  rfl

theorem b_one : s.b 1 = 0 := by rw [b,s.U_one,sub_self]

theorem b_mul (g h : G) : s.b (g*h) = s.b g + s.U g (s.b h) := by
  unfold b
  rw [s.U_mul,map_sub]
  abel

theorem b_norm_mul (g h : G) : ‖s.b (g*h)‖ ≤ ‖s.b g‖ + ‖s.b h‖ := by
  rw [s.b_mul]
  exact (norm_add_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem p_inner (g : G) : 2*⟪s.p,s.b g⟫ = -‖s.b g‖^2 := by
  have a : ‖s.p+s.b g‖^2 = ‖s.p‖^2 := by
    rw [b,add_sub_cancel,LinearIsometryEquiv.norm_map]
  rw [norm_add_sq_real] at a
  linarith only [a]

theorem one_mem {r : ℝ} (hr : 0 ≤ r) : 1 ∈ s.A r := by
  change ‖s.b 1‖ ≤ _
  rwa [s.b_one,norm_zero]

theorem mono : Monotone s.A := by
  intro x y h g hg
  exact (show ‖s.b g‖ ≤ x from hg).trans h

theorem A_mul {g h : G} {r q : ℝ} (hg : g ∈ s.A r) (hh : h ∈ s.A q) :
    g*h ∈ s.A (r+q) := (s.b_norm_mul g h).trans (add_le_add hg hh)

theorem into_D (into : s.Cover) : s.A (s.L+3*s.T) ⊆ ↑s.D := by
  intro g hg
  simpa only [mul_one,Finset.mem_coe] using into g hg 1 s.one 1 s.one

theorem into_S (into : s.Cover) {g : G} (hg : g ∈ s.A (s.L+3*s.T)) :
    ∀ k ∈ s.S, g*k ∈ s.D := by
  intro k hk
  simpa only [mul_one] using into g hg k hk 1 s.one

theorem S_subset (into : s.Cover) : s.S ⊆ s.D := by
  intro k hk
  simpa only [one_mul] using s.into_S into
    (s.one_mem (by linarith only [s.Lp,s.Tp])) k hk

end Orbit

end BabaiDiameter.LogLog.Bridge
