import BabaiDiameter.Motion.Step

/-! Iterate until the separation bound is violated. -/
set_option autoImplicit false
namespace BabaiDiameter.Motion
open Matrix Real Balance
variable {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
  {Ω S : Finset G} {M : G → Matrix I I ℂ} {ε r : ℝ} {n m : ℕ} {V : BallSystem G}

structure Iteration (V : BallSystem G) (n m : ℕ) (r : ℝ) (Ω : Finset G)
    (ε : ℝ) (M : G → Matrix I I ℂ) : Prop where
  large : (10:ℝ)^104 ≤ n
  pos : 0 ≤ r
  domain : V.sets ((100*n^2)^m*r) ⊆ Ω
  model : LocalModel Ω ε M
  sep : Separated Ω (1/20000) M
  fine : ε ≤ 1/10^51
  precise : 100*n^2*ε*√(Fintype.card I) ≤ 1/10^9
  sim : Simultaneous V n r
  length : 40000*√(Fintype.card I) < 2^m

namespace Iteration
variable (a : Iteration V n m r Ω ε M)
include a

theorem inc {i j : ℕ} (h : i ≤ j) : (100*(n:ℝ)^2)^i*r ≤ (100*(n:ℝ)^2)^j*r :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by nlinarith only [a.large]) h) a.pos

theorem start (i : ℕ) : r ≤ (100*(n:ℝ)^2)^i*r := by
  simpa only [pow_zero,one_mul] using a.inc (Nat.zero_le i)

theorem budget {i : ℕ} (hi : i < m) : Budget V n ((100*n^2)^i*r) Ω ε M := by
  refine ⟨a.large,a.pos.trans (a.start i),?_,a.model,a.sep,a.fine,a.precise,a.sim.mono (a.start i)⟩
  rw [← mul_assoc,← pow_succ']
  exact (V.mono (a.inc hi)).trans a.domain

theorem run (ne : 0 < S.card) (sub : S ⊆ V.sets r)
    (diff : ∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ V.sets r)
    {w : G} (hw : w ∈ V.sets r) (nw : w ≠ 1) (f : Failure S M w) :
    ∀ i ≤ m, ∃ v ∈ V.sets ((100*n^2)^i*r), v ≠ 1 ∧ Failure S M v ∧
      2^i*(M v-1).frobeniusNorm ≤ (M w-1).frobeniusNorm := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [pow_zero,one_mul]
    exact ⟨w,hw,nw,f,le_rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨u,hu,nu,fu,le⟩ := ih (Nat.le_of_succ_le hi)
    have more := V.mono (a.start i)
    obtain ⟨v,hv,nv,half⟩ := (a.budget hi).step ne (sub.trans more)
      (fun x hx y hy => more (diff x hx y hy)) hu nu fu
    rw [pow_succ',mul_assoc]
    refine ⟨v,hv,nv,fu.mono half,?_⟩
    rw [pow_succ,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [half]) (by positivity)) le

end Iteration
end BabaiDiameter.Motion
