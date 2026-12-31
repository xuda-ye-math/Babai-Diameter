import BabaiDiameter.LogLog.QuantumMarginal

/-! Feeding a random suffix into a common channel. The processed
conditional states remain within the prescribed trace norm of the target. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {ι κ Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ν : Law (Matrix ι ι ℂ)} {Ω : Matrix (κ × ι) (κ × ι) ℂ} {δ : ℝ}

private theorem suffix_distance {J : Type*} [Fintype J]
    {K : J → Matrix (κ × ι) (ι × ι) ℂ}
    (action : ∀ U ∈ unitaryGroup ι ℂ, channel K (pure U) =
      ((1:Matrix κ κ ℂ) ⊗ₖ U) * Ω * ((1:Matrix κ κ ℂ) ⊗ₖ U)ᴴ)
    (supp : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ)
    (close : ∀ U ∈ ν.support,
      (((1:Matrix κ κ ℂ) ⊗ₖ U) * Ω * ((1:Matrix κ κ ℂ) ⊗ₖ U)ᴴ - Ω).traceNorm ≤ δ)
    {X : Matrix ι ι ℂ} (unit : X ∈ unitaryGroup ι ℂ) :
    (((1:Matrix κ κ ℂ) ⊗ₖ X) * Ω * ((1:Matrix κ κ ℂ) ⊗ₖ X)ᴴ -
      channel K (choi (ν.map fun U => X * U))).traceNorm ≤ δ := by
  let V := (1:Matrix κ κ ℂ) ⊗ₖ X
  let W (U : Matrix ι ι ℂ) := (1:Matrix κ κ ℂ) ⊗ₖ U
  rw [traceNorm_sub_comm,choi_eq,mean_map,channel_mean]
  have b : ∀ U ∈ ν.support, (channel K (pure (X*U)) - V*Ω*Vᴴ).traceNorm ≤ δ := by
    intro U hu
    rw [action _ ((unitaryGroup ι ℂ).mul_mem unit (supp U hu))]
    have eq : (1:Matrix κ κ ℂ) ⊗ₖ (X*U) = V * W U := by
      unfold V W
      rw [← mul_kronecker_mul,Matrix.one_mul]
    rw [eq,conjTranspose_mul]
    have mul : V * W U * Ω * ((W U)ᴴ * Vᴴ) = V * (W U * Ω * (W U)ᴴ) * Vᴴ := by
      simp only [Matrix.mul_assoc]
    rw [mul]
    have v : V ∈ unitaryGroup (κ × ι) ℂ :=
      kron_unitary (unitaryGroup κ ℂ).one_mem unit
    exact (distance_conj v _ _).trans (close U hu)
  have r := mean_distance ν (A:=fun U => channel K (pure (X*U))) (B:=fun _ => V*Ω*Vᴴ) b
  rw [mean_const] at r
  exact r

theorem suffix [Nonempty ι] [Fintype Z] (μ : Law Z)
    {X : Z → Matrix ι ι ℂ} (unit : ∀ z, X z ∈ unitaryGroup ι ℂ)
    (supp : ∀ U ∈ ν.support, U ∈ unitaryGroup ι ℂ)
    (hΩ : State Ω)
    (marg : ∀ i j, ∑ a, Ω (a,i) (a,j) = ((Fintype.card ι:ℂ)⁻¹ • (1:Matrix ι ι ℂ)) i j)
    (close : ∀ U ∈ ν.support,
      (((1:Matrix κ κ ℂ) ⊗ₖ U) * Ω * ((1:Matrix κ κ ℂ) ⊗ₖ U)ᴴ - Ω).traceNorm ≤ δ)
    (d : 0 < δ ∧ δ ≤ 1) :
    0 ≤ entropy (avg μ (fun z =>
      ((1:Matrix κ κ ℂ) ⊗ₖ X z) * Ω * ((1:Matrix κ κ ℂ) ⊗ₖ X z)ᴴ)) - entropy Ω ∧
    entropy (avg μ (fun z =>
      ((1:Matrix κ κ ℂ) ⊗ₖ X z) * Ω * ((1:Matrix κ κ ℂ) ⊗ₖ X z)ᴴ)) - entropy Ω ≤
      entropy (choi (push X μ ν)) - entropy (choi ν) +
        2 * (Fintype.card κ : ℝ) * Fintype.card ι * δ * log (exp 1 / δ) := by
  obtain ⟨K,hk,act⟩ := marginal hΩ marg
  let Y (z : Z) := (1:Matrix κ κ ℂ) ⊗ₖ X z
  have good (z : Z) : Y z ∈ unitaryGroup (κ × ι) ℂ :=
    kron_unitary (unitaryGroup κ ℂ).one_mem (unit z)
  have source (z : Z) := choi_conditional unit supp z
  have target (z : Z) := hΩ.conj (good z)
  rw [← info_conj μ hΩ good,← increment μ unit supp]
  refine ⟨info_nonneg μ target,?_⟩
  have comp := info_channel μ K hk source
  have bound := info_continuity μ target (fun z => State.channel K hk (source z))
    (fun z => suffix_distance act supp close (unit z)) d.2
  rw [Fintype.card_prod,Nat.cast_mul,← mul_assoc] at bound
  exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) bound)).trans
    (add_le_add_left comp _)

end BabaiDiameter.LogLog.Quantum
