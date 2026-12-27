import BabaiDiameter.Mixing.Lift
import BabaiDiameter.Mixing.Spread

/-! A common short distribution for the natural action of a cover. -/
set_option autoImplicit false
namespace BabaiDiameter.Mixing
open Module Submodule Vtlean.NonVN
variable {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

open OrbitSize
variable {G : Type*} [Group G] {p : H →* G} {B : BallSystem G} {ρ : H →* (V ≃ₗ[K] V)}

def Short (p : H →* G) (B : BallSystem G) (r : ℝ) (μ : Law H) : Prop :=
  ∀ g ∈ μ.support, p g ∈ B.sets r

theorem Short.inverse {μ : Law H} {r : ℝ} (a : Short p B r μ) : Short p B r (μ.map Inv.inv) := by
  intro g hg
  obtain ⟨h,hh,rfl⟩ := Law.mem_support_map.mp hg
  rw [map_inv]
  exact B.inv (a h hh)

theorem Short.run {ν : Law H} (a : Short p B 1 ν) (j : ℕ) : Short p B j (Mixing.run ν j) := by
  induction j with
  | zero =>
    intro g hg
    rw [Mixing.run,Law.support_pure,Finset.mem_singleton] at hg
    rw [hg,map_one,Nat.cast_zero]
    exact B.one le_rfl
  | succ j ih =>
    intro g hg
    rw [Mixing.run,convolve] at hg
    obtain ⟨h,hh,hm⟩ := Law.mem_support_bind.mp hg
    obtain ⟨t,ht,rfl⟩ := Law.mem_support_map.mp hm
    rw [map_mul,Nat.cast_succ,add_comm]
    exact B.mul zero_le_one (Nat.cast_nonneg _) (a h hh) (ih t ht)

theorem walk [Finite V] [FiniteDimensional K V] (onto : Function.Surjective p)
    (irr : Irreducible ρ) (pos : 0 < (finrank K V:ℝ))
    (gen : Subgroup.closure (B.sets 1 : Set G) = ⊤) :
    ∃ μ : Law H, Short p B (steps (finrank K V)) μ ∧ Spread ρ μ := by
  have one : (1:G) ∈ B.sets 1 := B.one zero_le_one
  obtain ⟨ν,mv,sub⟩ := lazy irr (lifted onto gen one) (by simpa using one)
  exact ⟨_,Short.run (show Short p B 1 ν from fun _ h => sub h) _,spread pos mv⟩

theorem length {n : ℕ} (pos : 1 ≤ (n:ℝ)) : (steps n:ℝ) ≤ 33 * (n:ℝ)^7 := by
  unfold steps
  push_cast
  have a : (n:ℝ)^2 + 1 ≤ 2 * (n:ℝ)^2 := by linarith only [one_le_pow₀ pos (n:=2)]
  have b : (n:ℝ)+1 ≤ 2 * (n:ℝ) := by linarith
  have le : 8*((n:ℝ)^2+1)*(n+1:ℝ)*(n:ℝ)^4 ≤ 8*(2*(n:ℝ)^2)*(2*(n:ℝ))*(n:ℝ)^4 := by
    gcongr
  linarith only [le,one_le_pow₀ pos (n:=7)]


end BabaiDiameter.Mixing
