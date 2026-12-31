import BabaiDiameter.LogLog.OrderReplicasMatrices

/-! Replicate the state and its subspace to set the dimension of a single cycle observation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Orders
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

open Replication Quantum.Replicas in
theorem replicate {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    (V : BallSystem G) (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (ρ P : Matrix I I ℂ) (st : Quantum.State ρ) (proj : IsStarProjection P)
    {K F : ℝ} (big : 10^30 ≤ K) (dp : 1 ≤ P.rank)
    (small : 10^8*(P.rank:ℝ)*Real.log (2*K) ≤ F)
    (dom : P ≤ (K^3*(P.rank:ℝ)) • ρ)
    (move : ∀ z ∈ V.sets (K^2), (P*U z-U z*P).frobeniusNorm ≤ √(P.rank:ℝ)/K^20)
    (coeff : ∀ z ∈ V.sets (K^2), z ≠ 1 → ‖trace (ρ*U z)‖ ≤ 1/K^40)
    {t : ℕ} (tl : 2 ≤ t) (tu : (t:ℝ) ≤ K) :
    ∃ (L J : Type) (_ : Fintype L) (_ : DecidableEq L) (_ : Fintype J)
      (_ : DecidableEq J) (_ : Nonempty J) (A : G →* Matrix L L ℂ)
      (W : Matrix L J ℂ) (σ : Matrix L L ℂ),
      (∀ x, A x ∈ unitaryGroup L ℂ) ∧ Wᴴ*W=1 ∧ Quantum.State σ ∧
      F/10^5 ≤ (Fintype.card J:ℝ)*Real.log (2*t:ℝ) ∧
      (Fintype.card J:ℝ)*Real.log (2*t:ℝ) ≤ F/10^4 ∧
      W*Wᴴ ≤ (K^3*(Fintype.card J:ℝ)) • σ ∧
      (∀ z ∈ V.sets (K^2), (W*Wᴴ*A z-A z*(W*Wᴴ)).frobeniusNorm ≤
        √(Fintype.card J:ℝ)/K^20) ∧
      ∀ z ∈ V.sets (K^2), z ≠ 1 → ‖trace (σ*A z)‖ ≤ 1/K^40 := by
  obtain ⟨n,np,lo,hi⟩ := factor big dp small tl tu
  obtain ⟨X,iso,ran⟩ := proj.exists_isometry
  let W := X ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
  obtain ⟨wIso,wRan⟩ := isometry iso ran n
  let _ : Nonempty (Fin P.rank) := Fin.pos_iff_nonempty.mp dp
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp np
  have card : (Fintype.card (Fin P.rank × Fin n):ℝ) = (P.rank:ℝ)*n := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
  refine ⟨I × Fin n,Fin P.rank × Fin n,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,action U n,W,state ρ n,fun x => lift_unitary (uni x),
    wIso,state_ok np st,?_,?_,?_,?_,?_⟩
  · rwa [card]
  · rwa [card]
  · rw [card,show W*Wᴴ = liftMat n P from wRan]
    exact domination np dom
  · intro z hz
    rw [card,show W*Wᴴ = liftMat n P from wRan]
    exact Replication.motion n (Nat.cast_nonneg _) (move z hz)
  · intro z hz nz
    change ‖trace (state ρ n * liftMat n (U z))‖ ≤ _
    rw [Replication.coefficient np]
    exact coeff z hz nz

end BabaiDiameter.LogLog.Orders
