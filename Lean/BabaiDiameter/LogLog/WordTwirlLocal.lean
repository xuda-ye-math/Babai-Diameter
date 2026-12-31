import BabaiDiameter.LogLog.WordTwirlAverage

/-! Apply the two-support estimate inside the domain of the local model. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum.WordTwirl
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  {F : Finset G} {P : ℝ} {M : G → Matrix I I ℂ} {μ ν : _root_.Law G}

theorem local_error (large : 10^30 ≤ P) : 2*(1/P^100)+2*(1/P^11) ≤ 1/P^9 := by
  have p : 1 ≤ P := by linarith only [large]
  have pos := zero_lt_one.trans_le p
  have le := one_div_le_one_div_of_le (pow_pos pos 11)
    (pow_le_pow_right₀ p (by decide : 11 ≤ 100))
  apply le_trans (show 2*(1/P^100)+2*(1/P^11) ≤ 4*(1/P^11) by linarith only [le])
  field_simp
  nlinarith only [large]

theorem final_error (large : 10^30 ≤ P) : 3*(1/P^9) ≤ 1/P^5 := by
  have p : 1 ≤ P := by linarith only [large]
  have pos := zero_lt_one.trans_le p
  field_simp
  exact (show 3 ≤ P by linarith only [large]).trans (le_self_pow₀ p (by decide))

theorem fits (large : 10^30 ≤ P) : P^20 + P^60 ≤ P^100 := by
  have p : 1 ≤ P := by linarith only [large]
  apply le_trans _ (pow_le_pow_right₀ p (by decide : 61 ≤ 100))
  rw [pow_succ' P 60]
  apply le_trans _ (mul_le_mul_of_nonneg_right (by linarith only [large] : 2 ≤ P) (by positivity))
  rw [two_mul]
  exact add_le_add (pow_le_pow_right₀ p (by decide)) le_rfl

theorem local_comm (large : 10^30 ≤ P) (model : LocalModel (ball F (P^100)) (1/P^100) M)
    (supp : μ.support ⊆ ball F (P^60)) {x : G} (hx : x ∈ ball F (P^20))
    (dist : statDist (μ.map (fun y => x*y)) μ ≤ 1/P^11)
    {Q : Matrix I I ℂ} (q : Q.opNorm ≤ 1) :
    let A := avg μ (fun y => M y * Q * (M y)ᴴ)
    (A*M x-M x*A).opNorm ≤ 1/P^9 := by
  have p : 1 ≤ P := by linarith only [large]
  have a := ball_mono (pow_le_pow_right₀ p (by decide : 20 ≤ 100)) hx
  have b := supp.trans (ball_mono (pow_le_pow_right₀ p (by decide : 60 ≤ 100)))
  have c (y : G) (hy : y ∈ μ.support) : x*y ∈ ball F (P^100) :=
    ball_mono (fits large) (mem_ball_mul (by positivity) (by positivity) hx (supp hy))
  exact (forward_comm (model.unitary _ a) q (M:=M) (f:=fun y => x*y)
    (fun y hy => ⟨model.unitary y (b hy),model.unitary _ (c y hy)⟩)
    (fun y hy => model.approx x a y (b hy) (c y hy)) dist).trans (local_error large)

theorem reverse_avg (large : 10^30 ≤ P) (model : LocalModel (ball F (P^100)) (1/P^100) M)
    (supp : μ.support ⊆ ball F (P^20)) (Q : Matrix I I ℂ) :
    avg (μ.map Inv.inv) (fun a => (M a)ᴴ * Q * M a) = avg μ (fun a => M a * Q * (M a)ᴴ) := by
  have p : 1 ≤ P := by linarith only [large]
  rw [avg_map]
  apply avg_congr
  intro x hx
  rw [model.adjoint x (ball_mono (pow_le_pow_right₀ p (by decide)) (supp hx)),
    conjTranspose_conjTranspose]

end BabaiDiameter.LogLog.Quantum.WordTwirl
