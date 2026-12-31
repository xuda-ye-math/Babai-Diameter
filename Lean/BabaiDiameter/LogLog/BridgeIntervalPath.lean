import BabaiDiameter.LogLog.BridgeIntervalWide

/-! A bridge path carries its changing anchor and the ordered derivative product. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

structure Step (G : Type) [Group G] [Fintype G] (d : ℕ) where
  s : Frame G d
  into : s.orbit.Cover
  σ : ℝ
  ε : ℝ
  t : ℝ
  adm : s.Admissible σ ε t

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

def Step.next (a : Step G d) := a.s.anchorPoint a.ε a.t

def Step.map (a : Step G d) (h : E d) :=
  a.s.B a.ε a.t 1 (a.s.w+h)-a.s.B a.ε a.t 1 a.s.w

def Step.data (a : Step G d) : ℝ × (E d →L[ℝ] E d) :=
  (a.ε,fderiv ℝ (a.s.B a.ε a.t 1) a.s.w)

inductive Path (N : Scale) (U : G →* (E d ≃ₗᵢ[ℝ] E d)) :
    E d → E d → List (Step G d) → Prop
  | nil (v : E d) : Path N U v v []
  | cons {w : E d} {L : List (Step G d)} (a : Step G d) (eqn : a.s.N = N)
      (equ : a.s.U = U) (tail : Path N U a.next w L) : Path N U a.s.w w (a::L)

def applyPath : List (Step G d) → E d → E d
  | [] => id
  | a::L => fun h => applyPath L (a.map h)

def pathCost (L : List (Step G d)) : ℝ := ((L.map Step.data).map Prod.fst).sum

def pathFactor (N : Scale) (L : List (Step G d)) := exp (2*N.ξ * pathCost L)

namespace Scale

def multiplier (N : Scale) (ε : ℝ) := exp (2*N.ξ*ε)

def allowance (N : Scale) := 2*(N.m:ℝ)*(log N.R+1)

end Scale

variable (N : Scale) (a : Step G d) (L : List (Step G d))

theorem pathCost_nil : pathCost ([] : List (Step G d)) = 0 := rfl

theorem pathCost_cons : pathCost (a::L) = a.ε + pathCost L := rfl

theorem pathCost_nonneg : 0 ≤ pathCost L := by
  induction L with
  | nil => exact le_rfl
  | cons b M ih => exact add_nonneg b.adm.1.ep.le ih

theorem pathFactor_nil : pathFactor N ([] : List (Step G d)) = 1 := by
  rw [pathFactor,pathCost_nil,mul_zero,exp_zero]

theorem pathFactor_cons : pathFactor N (a::L) = pathFactor N L * N.multiplier a.ε := by
  rw [pathFactor,pathFactor,Scale.multiplier,pathCost_cons,add_comm,mul_add,exp_add]

theorem pathFactor_one : 1 ≤ pathFactor N L :=
  one_le_exp (mul_nonneg (mul_nonneg (by norm_num) N.ξp.le) (pathCost_nonneg _))

theorem pathFactor_pos : 0 < pathFactor N L := exp_pos _

theorem Step.multiplier_one (a : Step G d) : 1 ≤ N.multiplier a.ε :=
  one_le_exp (mul_nonneg (mul_nonneg (by norm_num) N.ξp.le) a.adm.1.ep.le)

theorem Step.multiplier_pos (a : Step G d) : 0 < N.multiplier a.ε := exp_pos _

theorem Step.map_zero (a : Step G d) : a.map 0 = 0 := by simp [Step.map]

theorem Step.move (a : Step G d) : ‖a.next-a.s.w‖ ≤ a.s.N.power 1152 :=
  a.s.anchor_move a.into a.adm

theorem Step.good (a : Step G d) : GoodDerivative a.s.N a.data.1 a.data.2 :=
  good_derivative a.s a.adm

end BabaiDiameter.LogLog.Bridge
