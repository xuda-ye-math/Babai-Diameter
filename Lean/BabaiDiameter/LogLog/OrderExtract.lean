import BabaiDiameter.LogLog.OrderExtractBand
import BabaiDiameter.LogLog.OrderExtractLift
import BabaiDiameter.LogLog.OrderExtractCopies

/-! Common order tests in a direct sum of an exact representation. -/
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

theorem repeated (small : d*K^700 ≤ F) {J : ℕ} (jp : 1 ≤ J)
    {ε : ℝ} (ep : 0 < ε) (es : ε ≤ 1/K^900)
    (budget : Real.log L/J + ε*Real.log (2*L/ε) ≤ 1/K^810)
    (leak : ∀ z ∈ V.sets ((2*J+1)*K^2), ((1-E)*U z*CFC.sqrt σ).frobeniusNorm ≤ ε)
    (coeff : ∀ z ∈ V.sets ((2*J+1)*K^2), z ≠ 1 → ‖trace (σ*U z)‖ ≤ 1/K^50) :
    Available V K F := by
  have p := kp big
  have sub : (J:ℝ)*K^2 ≤ (2*J+1)*K^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg K)
    linarith only [Nat.cast_nonneg (α:=ℝ) J]
  obtain ⟨ρ,rst,rs,_,rt,rm⟩ := Quantum.plateau V U uni E σ proj.isSelfAdjoint
    proj.isIdempotentElem st supp rank dp lp density (sq_pos_of_pos p) jp
    ep (eps_small big es) (fun x h => leak x (V.mono sub h)) coeff
  let N := ⌈d*K^600⌉₊
  obtain ⟨nd,low,cost⟩ := copy_count big dp (supported rs rank)
    (show d*K^600 ≤ (N:ℝ) from Nat.le_ceil _)
  obtain ⟨P,hp,pr,pl,spec⟩ := Quantum.copies rst le_rfl nd
  have np : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt nd)
  have near : (N:ℝ) ≤ 2*(P.rank:ℝ) := by
    have h : (N:ℝ) ≤ P.rank+(ρ.rank:ℝ) := by exact_mod_cast pr
    linarith only [low,h]
  have rp : 1 ≤ P.rank := by omega
  have price := copy_price big 600 dp small (Nat.cast_le (α:=ℝ) |>.mpr pl)
  refine ⟨I × Fin N,inferInstance,inferInstance,liftRep U N,normalized P,P,
    (fun x => Quantum.Replicas.lift_unitary (uni x)),state hp rp,hp,rp,price,
    state_dom hp rp big,?_,?_⟩
  · intro z hz
    have sm := (rm z hz).trans (mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ) ≤ 1000))
    exact square_to_comm big (frobeniusNorm_nonneg _) (Nat.cast_nonneg _)
      (copy_comm big (frobeniusNorm_nonneg _) np.le (Nat.cast_nonneg _) near cost sm
        (spec (U z) (uni z)).2)
  intro z hz nz
  rw [normalized_trace]
  refine (norm_le_norm_sub_add _ (trace (ρ*U z))).trans ?_
  exact (add_le_add ((spec (U z) (uni z)).1.trans (copy_trace np cost))
    (rt z hz nz)).trans (Extract.coeff big es)

end BabaiDiameter.LogLog.Orders
