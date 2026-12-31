import BabaiDiameter.LogLog.QuantumInvariantDistance

/-! A state of small rank with approximate invariance and the original
coefficient bound up to the leakage correction. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

namespace Stationary

theorem core {G ι : Type} [Group G] [Fintype G] [Fintype ι] [DecidableEq ι]
    (V : BallSystem G) (U : G →* Matrix ι ι ℂ) (uni : ∀ x, U x ∈ unitaryGroup ι ℂ)
    (E σ : Matrix ι ι ℂ) (proj : IsStarProjection E) (st : State σ) (supp : E*σ = σ)
    {d T δ : ℝ} (rank : (E.rank:ℝ) ≤ d) (dp : 1 ≤ d) (big : 10^30 ≤ T)
    (size : log (2*d) ≤ T)
    (leak : ∀ x ∈ V.sets (T^100), ((1-E)*U x*CFC.sqrt σ).frobeniusNorm ≤ 1/T^100)
    (coeff : ∀ x ∈ V.sets (T^100), x ≠ 1 → ‖trace (σ*U x)‖ ≤ δ) :
    ∃ ρ : Matrix ι ι ℂ, State ρ ∧ (ρ.rank:ℝ) ≤ d ∧
      (∀ x ∈ V.sets T, (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/T) ∧
      (∀ x ∈ V.sets T, (U x*ρ*(U x)ᴴ-ρ).traceNorm ≤ 1/T) ∧
      ∀ x ∈ V.sets T, x ≠ 1 → ‖trace (ρ*U x)‖ ≤ δ+4/T^100 := by
  have tp : 0 < T := by linarith only [big]
  obtain ⟨J,jp,jl,radius⟩ := radius big
  have a : (J:ℝ)*T ≤ T^100 := (mul_le_mul_of_nonneg_right
    (show (J:ℝ) ≤ 2*J+1 by linarith only [Nat.cast_nonneg (α:=ℝ) J]) tp.le).trans radius
  have den : d*σ.opNorm ≤ d :=
    mul_le_of_le_one_right (zero_le_one.trans dp)
      ((opNorm_le_traceNorm σ).trans_eq st.traceNorm_eq)
  obtain ⟨ρ,s,e,_,bound,approx⟩ := plateau V U uni E σ proj.isHermitian.eq proj.mul_self st supp
    rank dp dp den tp jp (by positivity : 0 < 1/T^100) (precision big)
    (fun x hx => leak x (V.mono a hx)) (fun x hx => coeff x (V.mono radius hx))
  have tight (x : G) (hx : x ∈ V.sets T) :
      (CFC.sqrt ρ*U x-U x*CFC.sqrt ρ).frobeniusNorm ≤ 1/(2*T) :=
    le_of_sq_le_sq ((approx x hx).trans (entropy_cost dp big size jl)) (by positivity)
  have r : ρ.rank ≤ E.rank := by simpa only [e] using rank_mul_le_left E ρ
  refine ⟨ρ,s,(Nat.cast_le.mpr r).trans rank,?_,?_,?_⟩
  · exact fun x hx => (tight x hx).trans (one_div_le_one_div_of_le tp (by linarith only [tp]))
  · intro x hx
    apply (distance s (uni x)).trans
    apply (mul_le_mul_of_nonneg_left (tight x hx) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    field_simp
  intro x hx ne
  apply (bound x hx ne).trans_eq
  ring

end Stationary

end BabaiDiameter.LogLog.Quantum
