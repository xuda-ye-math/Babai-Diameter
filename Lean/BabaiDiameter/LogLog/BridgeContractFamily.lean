import BabaiDiameter.LogLog.BridgeContractCommute

/-! A family of simultaneous tests and the low-entropy conclusion on the full set. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w z : E d} {L M : List (Step G d)}
  {f r : ℝ}
  {F Y : Finset G} {x : G}

omit [Fintype G] in
def Admissible (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) (C D : E d →L[ℝ] E d)
    (r ε : ℝ) (F : Finset G) (x : G) (Y : Finset G) : Prop :=
  ∀ u ∈ F, Ready U v C D r ε (rot u x) ∧ ∀ y ∈ Y, Ready U v C D r ε (rot u y)

def Tests (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (v : E d) (L M : List (Step G d))
    (f r : ℝ) (F : Finset G) (x : G) (Y : Finset G) :=
  Admissible U v (forward (L.map Step.data)) (forward (M.map Step.data))
    r (√f/N.R^80) F x Y

omit [Fintype G] in
def Tight (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) (z : E d) (r : ℝ)
    (F : Finset G) (x : G) (Y : Finset G) :=
  ∀ u ∈ F, ∀ y ∈ Y, ∀ t ∈ Y, ‖δ U z (twist u x y)-δ U z (twist u x t)‖ ≤ r/N.R^3

theorem low_tight (p : Path N U v w L) (q : Path N U w z M)
    (lp : pathCost L ≤ N.allowance) (lq : pathCost M ≤ N.allowance)
    (large : N.J ≤ f) (h : f ≤ N.R^4) (rp : 0 < r) (hi : r ≤ N.R^(0.335:ℝ))
    (a : Tests N U v L M f r F x Y) : Tight N U z r F x Y := by
  intro u hu y hy t ht
  have b (j : G) (hj : j ∈ Y) :
      ‖δ U z (twist u x j)-δ U z (rot u x)‖ ≤ 6*(r/N.R^7) := by
    rw [twist_eq]
    exact low_conjugate p q lp lq large h rp hi (a u hu).1 ((a u hu).2 j hj)
  have k := norm_sub_le_norm_sub_add_norm_sub
    (δ U z (twist u x y)) (δ U z (rot u x)) (δ U z (twist u x t))
  rw [norm_sub_rev (δ U z (rot u x))] at k
  have n := N.room_gain (by decide : 3+1 ≤ 7) (by linarith only [N.R_large] : 12 ≤ N.R) rp.le
  linarith only [n,k,b y hy,b t ht]

end Contract

end BabaiDiameter.LogLog.Bridge
