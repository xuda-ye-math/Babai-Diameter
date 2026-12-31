import BabaiDiameter.LogLog.ScreenSettings
import BabaiDiameter.LogLog.ScreenMix
import BabaiDiameter.LogLog.ScreenHigh
import BabaiDiameter.LogLog.ScreenTwo

/-! Admissible laws on the third ball and the two-point estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix HS Moments
open scoped ComplexOrder MatrixOrder

open BabaiDiameter.Testing (Scale)
variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
  {V : BallSystem G} {s : Scale} {R b α t : ℝ} {T : Radii V s R}
  {M : G → Matrix I I ℂ} {v y : Matrix I I ℂ} {u : Settings α} {μ ν : Law G}

structure Seed (T : Radii V s R) (μ : Law G) : Prop where
  sub : μ.support ⊆ V.sets (3*T.r)
  diffuse : Diffuse μ s.atom

theorem Seed.shift (a : Seed T μ) {x : G} (hx : x ∈ V.sets 2) :
    Shift T μ x R :=
  shift_of_radius (by linarith only [T.r_one]) (by norm_num)
    (by linarith only [T.room,T.r_one]) a.sub hx

theorem Seed.neutral (a : Seed T μ) : Shift T μ 1 R :=
  a.shift (V.one (by norm_num))
theorem Seed.op (a : Seed T μ) (h : Model (V.sets R) s.ε b M) :
    (avg μ M).opNorm ≤ 1 := average_op h a.neutral

namespace Estimate
variable (e : Estimate T M v t b) (a : Seed T μ)
include e a

theorem plain : (avg μ M * v).frobeniusNorm^2 ≤ (1+s.ζ)*t := by
  simpa only [e.model.laws.identity,Matrix.one_mul] using
    e.fixed_mean a.neutral (a.diffuse.mono s.diffuse)

theorem compare (d : Seed T ν) :
    3*(avg μ M*v).frobeniusNorm^2 + 3*(avg ν M*v).frobeniusNorm^2 -
      2*dot ((avg μ M)ᴴ*(avg μ M*v)) ((avg ν M)ᴴ*(avg ν M*v)) ≤
      4*((1+s.ζ/2)*t) + 24*s.ε := by
  simpa only [Compare.part,Compare.effect,e.model.laws.identity,Matrix.one_mul,
    conjTranspose_one,Averaging.square,Matrix.mul_assoc] using
    two_fixed e a.neutral d.neutral a.diffuse d.diffuse

end Estimate
end BabaiDiameter.LogLog.Screen
