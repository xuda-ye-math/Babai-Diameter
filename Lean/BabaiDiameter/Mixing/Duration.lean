import BabaiDiameter.Mixing.Action

/-! A finite lazy walk suffices for all pairs of subspaces. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

open Finset

noncomputable def run (ν : Law H) : ℕ → Law H
  | 0 => Law.pure 1
  | j+1 => convolve ν (run ν j)

end BabaiDiameter.Mixing
