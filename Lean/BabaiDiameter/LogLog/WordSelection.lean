import BabaiDiameter.LogLog.WordSelectionCount
import BabaiDiameter.LogLog.WordTwirl

/-! Select a common weighted family of words and a short law on
conjugators using the difference estimate and the two averaging laws. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Vtlean.NonVN Real
open scoped Classical ComplexOrder MatrixOrder

theorem word_selection {s : Scales} (large : 10^600 ≤ s.q)
    {G : Type} [Group G] [Fintype G] [Nontrivial G] (F : Finset G) (adm : Admissible F)
    (deep : Deep s.B (⊤ : Subgroup G)) (size : log (Nat.card G) ≤ s.a.Y)
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : G → Matrix I I ℂ) (unit : ∀ x, M x ∈ unitaryGroup I ℂ)
    (dim : (Fintype.card I:ℝ) ≤ (s.a.Y:ℝ)^2)
    (model : LocalModel (ball F ((s.P:ℝ)^100)) (1/(s.P:ℝ)^100) M)
    (gap : Gap (ball F ((s.P:ℝ)^100)) (1/10^242) M) :
    ∃ (x : Fin (testCount s) → G) (ν : Law G) (B : Matrix I I ℂ),
      (∀ i, x i ∈ ball F ((s.P:ℝ)^20)) ∧ ν.support ⊆ ball F ((s.P:ℝ)^60) ∧
      0 ≤ B ∧ B.opNorm ≤ 1 ∧ (Fintype.card I:ℝ)/10^243 ≤ B.trace.re ∧
      (∑ b, ∑ a, (rotateMean ν M ((M (x b))ᴴ * M (x a) * B)).frobeniusNorm^2) ≤
        2*(testCount s:ℝ)*Fintype.card I := by
  obtain ⟨lo,hi,_,_⟩ := count_specs large
  let r := (testCount s)^4
  have kp : 1 ≤ testCount s := le_trans (by decide) lo
  have rl : 100 ≤ r := lo.trans (le_self_pow₀ kp (by decide))
  have rh : (r:ℝ)^5 ≤ s.W := by
    unfold r
    rw [Nat.cast_pow,← pow_mul]
    exact hi
  have rP : (r:ℝ) ≤ s.P :=
    (le_self_pow₀ (Nat.one_le_cast.mpr (by omega : 1 ≤ r)) (by decide : 5 ≠ 0)).trans
      (rh.trans s.W_le_P)
  have big : 10^30 ≤ (s.P:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 30 ≤ 600)).trans
      (large.trans (s.q_le.trans (s.ℓ_le.trans s.W_le_P)))
  have room : 2*(Fintype.card I:ℝ) ≤ s.P := calc
    _ ≤ (s.a.Y:ℝ)*(s.a.Y:ℝ)^2 := mul_le_mul s.Y2 dim (Nat.cast_nonneg _) s.Yp.le
    _ = (s.a.Y:ℝ)^3 := by ring
    _ ≤ _ := s.Y_power (by norm_num; linarith only [s.ℓ_large])
  have dimP : (Fintype.card I:ℝ) ≤ s.P :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans room
  obtain ⟨w,hw,nw,root⟩ := root_word large F adm deep size rl rh M model
  obtain ⟨μ,ν,mshort,nshort,near,comm⟩ := word_twirl F big (size.trans s.Y_bound) M model w hw
  let B := WordTwirl.weight (M w)
  have word : w ∈ ball F ((s.P:ℝ)^100) := ball_mono (le_self_pow₀ s.P1 (by decide)) hw
  obtain ⟨pos,op,tr,cut⟩ := weight_spec (unit w) (gap w word nw)
  have star : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp pos).isHermitian
  have weak (θ : Matrix I I ℂ) (st : State θ) (b : G) :
      μ.ex (fun a => ‖(θ*((M b)ᴴ * M a * B)).trace‖) ≤ 2/Real.sqrt (r:ℝ) :=
    difference_estimate s.P_large dimP (by omega : 10 ≤ r) rP (ball F (s.P:ℝ)) M
      (fun z _ => unit z) B star op
      (fun E proj rank leak => (cut E).trans (root E proj rank leak))
      μ M (fun z _ => unit z) near θ st (M b) (unit b)
  have steps : 1 ≤ s.a.W^10 := one_le_pow₀ (Nat.one_le_cast.mp s.W1)
  obtain ⟨x,sub,bound⟩ := select_tests μ ν M M B unit (fun z _ => unit z) op
    (testCount s) kp (by linarith only [s.P_large] : 10 ≤ (s.P:ℝ)) room
    (fun θ st b _ => weak θ st b) comm _ steps
    (sampling_error (Nat.cast_pos.mpr Fintype.card_pos) dim lo hi)
  exact ⟨x,ν,B,fun i => mshort (sub i),nshort,pos,op,tr,bound⟩

end BabaiDiameter.LogLog.Quantum
