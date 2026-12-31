import BabaiDiameter.LogLog.ScreenCap
import BabaiDiameter.LogLog.ScreenGaps

/-! Constants independent of the group and the dimension. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Screen
open Real Matrix Moments
open BabaiDiameter.Testing (Scale)

structure Settings (α : ℝ) where
  c : ℝ
  δ : ℝ
  η : ℝ
  ξ : ℝ
  ζ : ℝ
  j : ℕ
  D : Finset ℂ
  K : ℝ
  ap : 0 < α
  asmall : α ≤ 1
  cdef : c = α^2/4
  cp : 0 < c
  cs : c ≤ 1
  ddef : δ = c^2/10^8
  dp : 0 < δ
  ds : δ ≤ 1
  edef : η = δ/1000
  hp : 0 < η
  hs : η ≤ 1/1000
  xp : 0 < ξ
  xs : ξ ≤ η^3/10^10
  net : PhaseNet η D
  jc : 2*(20/c) ≤ exp (ξ*j)
  zp : 0 < ζ
  zs : ζ ≤ ξ
  za : ζ ≤ α/4
  zd : ζ ≤ δ/1000
  zdef : ζ * (2:ℝ)^j = ξ
  large : 1000 ≤ K

structure Setup {α : ℝ} (u : Settings α) (s : Scale) where
  N : ℕ
  eq : s.n = N*2^u.j
  big : 10000 ≤ u.η^2*N
  space : 2*(s.n:ℝ)+log (u.D.card:ℝ) ≤ s.h/10
  zeta : s.ζ = u.ζ

end BabaiDiameter.LogLog.Screen
