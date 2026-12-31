import BabaiDiameter.LogLog.SegmentWeakWord

/-! Iterating the second-moment improvement on nonidentity words. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder commutatorElement Classical

namespace Weak

variable {G I J X : Type} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {m L : ℝ} {A B : Matrix I I ℂ}

theorem conjugate_energy (u : A ∈ unitaryGroup I ℂ) :
    (A*B*Aᴴ-1).frobeniusNorm^2 = (B-1).frobeniusNorm^2 := by
  have l : Aᴴ*A = 1 := mem_unitaryGroup_iff'.mp u
  have r : A*Aᴴ = 1 := mem_unitaryGroup_iff.mp u
  rw [← frobeniusNorm_isometry_conj l (B-1),Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,r]

theorem improve (big : 10 ≤ L) (len : 100*m ≤ L^2) (mp : 1 ≤ m)
    {v z d : ℝ} (n : ℕ) (vp : 0 ≤ v) (zp : 0 ≤ z)
    (cost : v ≤ 4*d/L^(2*n:ℕ)+100*m*z) :
    32*m/L^4*v + 16*m*z ≤ 4*d/L^(2*(n+1):ℕ)+100*m*z := by
  have lp : 0 < L := by linarith
  have fac : 32*m/L^4 ≤ 1/L^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (4:ℕ) = 2+2 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have out : 100*m*z/L^2 ≤ m*z := by
    rw [div_le_iff₀ (by positivity),mul_assoc 100,mul_comm (m*z)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  refine (add_le_add_left (mul_le_mul_of_nonneg_right fac vp) _).trans ?_
  rw [one_div,inv_mul_eq_div]
  apply (add_le_add_left (div_le_div_of_nonneg_right cost (sq_nonneg _)) _).trans
  rw [add_div,div_div,show 2*(n+1) = 2*n+2 by omega,pow_add]
  linarith only [out,mul_nonneg (zero_le_one.trans mp) zp]

theorem iterate (V : BallSystem G) (U : G →* Matrix J J ℂ)
    (uni : ∀ x, U x ∈ unitaryGroup J ℂ) (W : Matrix J I ℂ)
    {a ε : ℝ} (ap : 0 ≤ a) (ep : 0 ≤ ε) (M : G → Matrix I I ℂ)
    (unit : ∀ x ∈ V.sets a, M x ∈ unitaryGroup I ℂ)
    (near : ∀ x ∈ V.sets a, (U x*W-W*M x).frobeniusNorm ≤ ε)
    (μ : Law X) (x : X → G) (good : ∀ i, x i ∈ V.sets a ∧ x i ≠ 1)
    (big : 10 ≤ L) (len : 100*m ≤ L^2) (mp : 1 ≤ m) (n : ℕ)
    (pass : ∀ y ∈ V.sets ((8:ℝ)^n*a), y ≠ 1 →
      ∃ g ∈ V.sets a, 1/m ≤ μ.pr (fun i => ⁅x i,g*y*g⁻¹⁆ ≠ 1))
    (Z : Matrix I I ℂ) (ps : 0 ≤ Z)
    (small : mean μ (fun i => (M (x i)-1)*(M (x i)-1)ᴴ) ≤ (8/L^4) • (1:Matrix I I ℂ)+Z) :
    ∃ y A, y ≠ 1 ∧ Word V U W a ε y A ((8:ℝ)^n) ∧
      (A-1).frobeniusNorm^2 ≤ 4*(Fintype.card I:ℝ)/L^(2*n:ℕ)+100*m*Z.trace.re := by
  have zp : 0 ≤ Z.trace.re := (nonneg_iff_posSemidef.mp ps).re_trace_nonneg
  have letter (g : G) (hg : g ∈ V.sets a) := Word.letter ap hg (unit g hg) (near g hg)
  induction n with
  | zero =>
    obtain ⟨i,_⟩ := μ.support_nonempty
    rw [pow_zero,mul_zero,pow_zero,div_one]
    exact ⟨x i,M (x i),(good i).2,letter _ (good i).1,
      (energy (unit _ (good i).1)).trans (le_add_of_nonneg_right (by positivity))⟩
  | succ n ih =>
    have sub : V.sets ((8:ℝ)^n*a) ⊆ V.sets ((8:ℝ)^(n+1)*a) :=
      V.mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) ap)
    obtain ⟨y,A,ny,word,cost⟩ := ih (fun z hz => pass z (sub hz))
    obtain ⟨g,hg,prob⟩ := pass y (sub word.mem) ny
    have b := (letter g hg).action word uni
    obtain ⟨i,ni,h⟩ := choose_step μ (fun i => M (x i)) (fun i => unit _ (good i).1)
      b.unit ps small (fun i => ⁅x i,g*y*g⁻¹⁆ ≠ 1) mp prob
    have next := (letter _ (good i).1).comm b uni
    refine ⟨_,_,ni,next.extend ?_ ap ep,?_⟩
    · rw [pow_succ]
      linarith only [one_le_pow₀ (show (1:ℝ) ≤ 8 by norm_num) (n := n)]
    rw [conjugate_energy (unit g hg)] at h
    exact h.trans (improve big len mp n (sq_nonneg _) zp cost)

end Weak
end BabaiDiameter.LogLog.Bridge
