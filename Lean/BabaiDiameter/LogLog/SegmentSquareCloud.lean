import BabaiDiameter.LogLog.SegmentSquareBracket

/-! A step samples both children independently and a single conjugator.
Condition the joint law on obtaining a nonidentity commutator. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped Classical ComplexOrder MatrixOrder commutatorElement

namespace Squares

variable {I G : Type}
variable [Fintype I] [DecidableEq I] {c b : ℝ}

structure Cloud (G I : Type) where
  idx : Type
  μ : Law idx
  x : idx → G
  A : idx → Matrix I I ℂ
  ζ : idx → ℂ

namespace Cloud

variable {d : Cloud G I} {σ : Law G}

def moment (d : Cloud G I) :=
  mean d.μ (fun i => quad (delta (d.A i) (d.ζ i)))

abbrev Index (d : Cloud G I) := G × d.idx × d.idx

def trial (d : Cloud G I) (σ : Law G) : Law d.Index := σ.prod (d.μ.prod d.μ)

def matrix (d : Cloud G I) (M : G → Matrix I I ℂ) (p : d.Index) :=
  bracket (turn (M p.1) (d.A p.2.1)) (d.A p.2.2)

theorem product (u : ∀ i ∈ d.μ.support, d.A i ∈ unitaryGroup I ℂ)
    (z : ∀ i ∈ d.μ.support, ‖d.ζ i‖ = 1)
    (M : G → Matrix I I ℂ) (v : ∀ g ∈ σ.support, M g ∈ unitaryGroup I ℂ)
    (h : Upper d.moment c b) (cn : 0 ≤ c) :
    Upper (mean (d.trial σ) fun p => quad (delta (d.matrix M p) 1))
      (2*(c*c+c*c)) (2*(c*b+4*b+(c*b+4*b))) := by
  rw [trial,mean_prod]
  apply Upper.average
  intro g hg
  have rot : Upper (mean d.μ fun i => quad (delta (turn (M g) (d.A i)) (d.ζ i))) c b := by
    simp only [turn_delta (v g hg),mean_conj]
    exact h.rotate (v g hg)
  exact rot.bracket h cn (fun i hi => unit_turn (v g hg) (u i hi)) u z

variable [Group G]

def label (d : Cloud G I) (p : d.Index) :=
  ⁅p.1*d.x p.2.1*p.1⁻¹,d.x p.2.2⁆

def step (d : Cloud G I) (σ : Law G) (M : G → Matrix I I ℂ) : Cloud G I where
  idx := d.Index
  μ := (d.trial σ).cond fun p => d.label p ≠ 1
  x := d.label
  A := d.matrix M
  ζ := fun _ => 1

def Active (d : Cloud G I) (σ : Law G) : Prop :=
  9/10 ≤ (d.trial σ).pr (fun p => d.label p ≠ 1)

theorem conditioned (u : ∀ i ∈ d.μ.support, d.A i ∈ unitaryGroup I ℂ)
    (z : ∀ i ∈ d.μ.support, ‖d.ζ i‖ = 1)
    (M : G → Matrix I I ℂ) (v : ∀ g ∈ σ.support, M g ∈ unitaryGroup I ℂ)
    (h : Upper d.moment c b) (cn : 0 ≤ c) (cu : c ≤ 1) (bn : 0 ≤ b)
    (active : d.Active σ) :
    Upper (d.step σ M).moment (8*c^2) (32*b) := by
  have bound := (product u z M v h cn).mul (by norm_num : (0:ℝ) ≤ 3/2)
  have e := mean_cond (d.trial σ) _ active
    (A:=fun p => quad (delta (d.matrix M p) 1)) (fun _ _ => quad_nonneg _)
  refine (bound.lower e).weaken ?_ ?_
  · linarith only [sq_nonneg c]
  · linarith only [bn,mul_le_mul_of_nonneg_right cu bn]

end Cloud
end Squares
end BabaiDiameter.LogLog.Bridge
