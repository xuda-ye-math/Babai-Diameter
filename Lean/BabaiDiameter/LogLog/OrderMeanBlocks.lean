import BabaiDiameter.LogLog.OrderMeanGram

/-! Each positive power has two occupied blocks. A collision in either
one requires the lists of the two labels to intersect. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real Finset
open scoped Classical ComplexOrder MatrixOrder

namespace Compression

variable {G I J Λ : Type} [Group G] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype Λ]
  {W : Matrix I J ℂ} {ρ : Matrix I I ℂ} {K : ℝ} {t : ℕ} {X H : Λ → G}
  {U : G →* Matrix I I ℂ}

open Quantum.Cycle

def risk (μ : Law Λ) (t : ℕ) (X H : Λ → G) : ℝ :=
  μ.ex (fun i => μ.pr (fun j => ∃ z, Listed t (X i) (H i) z ∧ Listed t (X j) (H j) z))

omit [Fintype Λ] in
theorem risk_nonneg (μ : Law Λ) : 0 ≤ risk μ t X H :=
  μ.ex_nonneg _ (fun _ => μ.pr_nonneg _)

omit [DecidableEq J] [Fintype J] in
theorem blocks (μ : Law Λ) (A B C D : Λ → Matrix J J ℂ) :
    (∑ i, μ.mass i • fromBlocks (A i) (B i) (C i) (D i)) =
      fromBlocks (∑ i, μ.mass i • A i) (∑ i, μ.mass i • B i)
        (∑ i, μ.mass i • C i) (∑ i, μ.mass i • D i) := by
  ext x y
  cases x <;> cases y <;> simp only [Matrix.sum_apply,Matrix.smul_apply,
    fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]

omit [DecidableEq J] in
theorem squares (A B C D : Matrix J J ℂ) :
    (fromBlocks A B C D).frobeniusNorm^2 =
      A.frobeniusNorm^2 + C.frobeniusNorm^2 + (B.frobeniusNorm^2 + D.frobeniusNorm^2) := by
  simp only [frobeniusNorm_sq_eq_re_trace,RCLike.re_to_complex,fromBlocks_conjTranspose,
    fromBlocks_multiply,block_trace,trace_add,Complex.add_re]

theorem piece (uni : ∀ x, U x ∈ unitaryGroup I ℂ) (iso : Wᴴ*W = 1)
    (st : Quantum.State ρ) (kp : 0 < K) (dom : W*Wᴴ ≤ (K^3*(Fintype.card J:ℝ)) • ρ)
    (coeff : ∀ i j z z', Listed t (X i) (H i) z → Listed t (X j) (H j) z' → z ≠ z' →
      ‖trace (ρ*U (z⁻¹*z'))‖ ≤ 1/K^40)
    (μ : Law Λ) (j : ℕ) (jp : 0 < j) (jl : j < 2*t) :
    (∑ i, μ.mass i • ((double W)ᴴ*turn U (X i) (H i)^j*double W)).frobeniusNorm^2 ≤
      2*(K^3*(Fintype.card J:ℝ)*(1/K^40 + risk μ t X H)) := by
  let R := K^3*(Fintype.card J:ℝ)*(1/K^40 + risk μ t X H)
  have each (Z : Λ → G) (h : ∀ i, Listed t (X i) (H i) (Z i)) :
      (∑ i, μ.mass i • (Wᴴ*U (Z i)*W)).frobeniusNorm^2 ≤ R := by
    have le := block uni iso st kp dom coeff μ Z h (fun _ => 1) (fun _ => (norm_one).le)
    simp only [one_smul] at le
    apply le.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine add_le_add le_rfl (μ.ex_mono fun i => μ.pr_mono ?_)
    intro j eq
    exact ⟨Z i,h i,eq.symm ▸ h j⟩
  rcases Nat.even_or_odd j with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · have np : 0 < n := by omega
    have hn : n < t := by omega
    have a := each (fun i => X i^n) (fun _ => .inl ⟨n,np,hn,.inl rfl⟩)
    have b := each (fun i => H i*X i^n*(H i)⁻¹) (fun _ => .inl ⟨n,np,hn,.inr rfl⟩)
    simp only [← two_mul,turn_even,double_block,Matrix.mul_zero,Matrix.zero_mul]
    rw [blocks,squares]
    simp only [smul_zero,sum_const_zero,frobeniusNorm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,add_zero]
    exact (add_le_add a b).trans_eq (two_mul R).symm
  · have hn : n < t := by omega
    have a := each (fun i => H i*X i^n) (fun _ => .inr ⟨n,hn,.inl rfl⟩)
    have b := each (fun i => X i^(n+1)*(H i)⁻¹) (fun _ => .inr ⟨n,hn,.inr rfl⟩)
    simp only [turn_odd,double_block,Matrix.mul_zero,Matrix.zero_mul]
    rw [blocks,squares]
    simp only [smul_zero,sum_const_zero,frobeniusNorm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,add_zero]
    exact (add_le_add a b).trans_eq (two_mul R).symm

end Compression
end BabaiDiameter.LogLog.Orders
