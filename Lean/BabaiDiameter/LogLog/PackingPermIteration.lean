import BabaiDiameter.LogLog.PackingPermActive
import BabaiDiameter.LogLog.PackingHitHeavy

/-! The iterated commutator law and the cost of moving up the derived series. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

namespace Permutations
variable {G : Type} [Group G]

def advance (μ ν : Law G) :=
  (μ.prod (ν.prod ν)).map (fun z => ⁅z.1⁻¹*z.2.1*z.1,z.2.2⁆)

def sequence (μ : Law G) : ℕ → Law G
  | 0 => μ
  | i+1 => advance μ (sequence μ i)

private theorem advance_support {μ ν : Law G} {A : Finset G} {i : ℕ}
    {d : ℝ} (dn : 0 ≤ d) (sub : μ.support ⊆ ball A d)
    (old : ∀ g ∈ ν.support, g ∈ ball A d ∧ g ∈ Layers.term (⊤ : Subgroup G) i) :
    ∀ g ∈ (advance μ ν).support,
      g ∈ ball A (d*8) ∧ g ∈ Layers.term (⊤ : Subgroup G) (i+1) := by
  intro g hg
  obtain ⟨⟨a,b,c⟩,hm,rfl⟩ := Law.mem_support_map.mp hg
  obtain ⟨ha,hbc⟩ := Law.mem_support_prod.mp hm
  obtain ⟨hb,hc⟩ := Law.mem_support_prod.mp hbc
  obtain ⟨lb,mb⟩ := old b hb
  obtain ⟨lc,mc⟩ := old c hc
  have la : a ∈ ball A d := sub ha
  have lu : a⁻¹*b*a ∈ ball A (d+d+d) :=
    mem_ball_mul (add_nonneg dn dn) dn (mem_ball_mul dn dn (mem_ball_inv la) lb) la
  have mu : a⁻¹*b*a ∈ Layers.term (⊤ : Subgroup G) i := by
    simpa only [inv_inv] using Subgroup.Normal.conj_mem b mb a⁻¹
  refine ⟨?_,Subgroup.commutator_mem_commutator mu mc⟩
  have un := add_nonneg (add_nonneg dn dn) dn
  rw [commutatorElement_def]
  exact ball_mono (by linarith only [dn]) (mem_ball_mul (by positivity) dn
    (mem_ball_mul (by positivity) un (mem_ball_mul un dn lu lc)
      (mem_ball_inv lu)) (mem_ball_inv lc))

theorem sequence_support {μ : Law G} {A : Finset G} {R : ℝ} (rn : 0 ≤ R)
    (sub : μ.support ⊆ ball A R) (i : ℕ) :
    ∀ g ∈ (sequence μ i).support,
      g ∈ ball A (R*8^i) ∧ g ∈ Layers.term (⊤ : Subgroup G) i := by
  induction i with
  | zero =>
    rw [sequence,pow_zero,mul_one,Layers.zero]
    exact fun _ h => ⟨sub h,Subgroup.mem_top _⟩
  | succ i ih =>
    have le : R ≤ R*8^i := le_mul_of_one_le_right rn (one_le_pow₀ (by norm_num))
    rw [sequence,pow_succ,← mul_assoc]
    exact advance_support (rn.trans le) (sub.trans (ball_mono le)) ih

theorem sequence_length {B : ℝ} {t : ℕ} (bp : 10^30 ≤ B) (dep : (2:ℝ)^t ≤ B) :
    B^4000*8^t ≤ B^2000001 := by
  have b1 : 1 ≤ B := by linarith only [bp]
  have b0 := zero_le_one.trans b1
  have u : (8:ℝ)^t ≤ B^3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,Nat.mul_comm 3 t,pow_mul]
    exact pow_le_pow_left₀ (by positivity) dep 3
  exact (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ B^4000)).trans
    (by rw [← pow_add]; exact pow_le_pow_right₀ b1 (by decide))

variable {I : Type} [Fintype I]

theorem sequence_heavy (p : G →* Equiv.Perm I) (μ : Law G) {B d : ℝ}
    (start : heavy p B μ ≤ d)
    (step : ∀ ν : Law G, heavy p B (advance μ ν) ≤ 2*heavy p B ν + d) (t : ℕ) :
    heavy p B (sequence μ t) ≤ ((2:ℝ)^(t+1)-1)*d := by
  induction t with
  | zero => norm_num [sequence]; linarith only [start]
  | succ i ih =>
    rw [sequence,pow_succ (2:ℝ) (i+1)]
    exact (step _).trans (by linarith only [ih])

end Permutations

end BabaiDiameter.LogLog.Packing
