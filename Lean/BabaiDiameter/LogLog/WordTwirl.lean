import BabaiDiameter.LogLog.WordTwirlProduct
import BabaiDiameter.LogLog.WordTwirlGrowth
import BabaiDiameter.LogLog.WordTwirlLocal

/-! Two short laws control the commutators of every averaged state and
every averaged contraction against the weighted differences. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

theorem word_twirl {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I] [Nonempty I]
    (F : Finset G) {P : ℝ} (large : 10^30 ≤ P) (size : Real.log (Nat.card G) ≤ P)
    (M : G → Matrix I I ℂ) (model : LocalModel (ball F (P^100)) (1/P^100) M)
    (w : G) (hw : w ∈ ball F P) :
    ∃ μ ν : _root_.Law G, μ.support ⊆ ball F (P^20) ∧ ν.support ⊆ ball F (P^60) ∧
      (∀ Q : Matrix I I ℂ, State Q → ∀ z ∈ ball F P,
        let A := avg μ (fun a => (M a)ᴴ * Q * M a)
        (A*M z-M z*A).opNorm ≤ 1/P^9) ∧
      (∀ Q : Matrix I I ℂ, Q.opNorm ≤ 1 → ∀ b ∈ μ.support, ∀ a ∈ μ.support,
        let A := avg ν (fun y => M y * Q * (M y)ᴴ)
        let T := (M b)ᴴ * M a * WordTwirl.weight (M w)
        (A*T-T*A).opNorm ≤ 1/P^5) := by
  have p : 1 ≤ P := by linarith only [large]
  have pos := zero_lt_one.trans_le p
  obtain ⟨ρ,hρ,dρ⟩ := WordTwirl.slow_ball F large size pos.le
  obtain ⟨ν,hν,dν⟩ := WordTwirl.slow_ball F large size (pow_nonneg pos.le 20)
  have cost : ρ.support ⊆ ball F (P^20) := by
    rw [← pow_succ] at hρ
    exact hρ.trans (ball_mono (pow_le_pow_right₀ p (by decide)))
  have small : (ρ.map Inv.inv).support ⊆ ball F (P^20) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Law.mem_support_map.mp hx
    exact mem_ball_inv (cost hy)
  have outer : ν.support ⊆ ball F (P^60) := by
    rw [← pow_add] at hν
    exact hν.trans (ball_mono (pow_le_pow_right₀ p (by decide)))
  have first : ball F P ⊆ ball F (P^20) := ball_mono (le_self_pow₀ p (by decide))
  refine ⟨ρ.map Inv.inv,ν,small,outer,?_,?_⟩
  · intro Q hQ z hz
    have norm := hQ.1.opNorm_le_one (Matrix.le_iff.mp hQ.le_one)
    dsimp only
    rw [WordTwirl.reverse_avg large model cost]
    exact WordTwirl.local_comm large model
      (cost.trans (ball_mono (pow_le_pow_right₀ p (by decide)))) (first hz) (dρ z hz) norm
  · intro Q hQ b hb a ha
    have unit (x : G) (hx : x ∈ ball F (P^20)) :=
      model.unitary x (ball_mono (pow_le_pow_right₀ p (by decide)) hx)
    have commute (x : G) (hx : x ∈ ball F (P^20)) :=
      WordTwirl.local_comm large model outer hx (dν x hx) hQ
    exact (WordTwirl.weighted_comm (unit _ (small hb)) (unit _ (small ha)) (unit _ (first hw))
      (commute _ (small hb)) (commute _ (small ha)) (commute _ (first hw))).trans
      (WordTwirl.final_error large)

end BabaiDiameter.LogLog.Quantum
