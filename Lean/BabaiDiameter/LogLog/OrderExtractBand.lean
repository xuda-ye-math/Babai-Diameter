import BabaiDiameter.LogLog.OrderExtractSmooth
import BabaiDiameter.LogLog.QuantumBand

/-! Common order-test projection from one spectral band. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open Extract

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (V : BallSystem G) (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (E σ : Matrix I I ℂ) (proj : IsStarProjection E) (st : Quantum.State σ)
    (supp : E*σ = σ) {K F d L : ℝ} (rank : (E.rank:ℝ) ≤ d) (dp : 1 ≤ d)
    (big : 10^30 ≤ K) (lp : 1 ≤ L) (density : d*σ.opNorm ≤ L)

include uni proj st supp rank dp big lp density

theorem extract (small : 10^8*d*Real.log (2*K) ≤ F) (logs : Real.log (2*L) ≤ K^2)
    (leak : ∀ z ∈ V.sets (K^300), ((1-E)*U z*CFC.sqrt σ).frobeniusNorm ≤ 1/K^1000)
    (coeff : ∀ z ∈ V.sets (K^300), z ≠ 1 → ‖trace (σ*U z)‖ ≤ 1/K^50) :
    Available V K F := by
  have p := kp big
  let J := ⌈K^250⌉₊
  have jl : K^250 ≤ (J:ℝ) := Nat.le_ceil _
  have jp : 1 ≤ J ∧ (2*(J:ℝ)+1)*K^2 ≤ K^300 :=
    ceiling big (one_le_pow₀ (k1 big)) le_rfl
  have sub : (J:ℝ)*K^2 ≤ K^300 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg K)) jp.2
    linarith only [Nat.cast_nonneg (α:=ℝ) J]
  have es := reciprocal big (show 900 ≤ 1000 by decide)
  obtain ⟨ρ,rst,rs,rc,rt,rm⟩ := Quantum.plateau V U uni E σ proj.isSelfAdjoint
    proj.isIdempotentElem st supp rank dp lp density (sq_pos_of_pos p) jp.1
    (by positivity : 0 < 1/K^1000) (eps_small big es)
    (fun x h => leak x (V.mono sub h)) (fun x h => coeff x (V.mono jp.2 h))
  have l : 1 ≤ 2*L := by linarith only [lp]
  obtain ⟨P,hp,pr,pl,dom,c⟩ := Quantum.band rst (supported rs rank) dp l rc
    ((by norm_num : (10:ℝ)^20 ≤ 10^30).trans big) logs
  refine ⟨I,inferInstance,inferInstance,U,ρ,P,uni,rst,hp,pr,rank_price big pl small,?_,?_,?_⟩
  · exact dom.trans (smul_le_smul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (domination big logs) (Nat.cast_nonneg _)) rst.1.nonneg)
  · intro z hz
    exact square_to_comm big (frobeniusNorm_nonneg _) (Nat.cast_nonneg _)
      ((c (U z) (uni z) ((rm z hz).trans (common_budget big jl lp logs))).trans
        (comm_bound big (Nat.cast_nonneg _)))
  intro z hz nz
  exact (rt z hz nz).trans
    ((le_add_of_nonneg_left (by positivity)).trans (Extract.coeff big es))

end BabaiDiameter.LogLog.Orders
