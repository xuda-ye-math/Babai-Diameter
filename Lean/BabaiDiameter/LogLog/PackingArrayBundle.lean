import BabaiDiameter.LogLog.PackingArrayDistance

/-! A single spectral decomposition for a commuting family, including zero-rank blocks. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Packing.Spectral
open Matrix Real Finset HS Quantum Diagonal
open scoped Classical commutatorElement ComplexOrder MatrixOrder

structure Bundle {G I : Type} [Group G] [Fintype I] [DecidableEq I] (V : BallSystem G)
    (Z : Finset G) (k d T δ : ℝ) (U : G →* Matrix I I ℂ) (J : Type) [Fintype J] where
  uni : ∀ a, U a ∈ unitaryGroup I ℂ
  big : 10^30 ≤ k
  dp : 1 ≤ d
  gap : 1/k^2 ≤ δ
  small : δ ≤ 1
  Q : J → Matrix I I ℂ
  W : J → Matrix I I ℂ
  ζ : J → G → ℂ
  proj : ∀ j, IsStarProjection (Q j)
  psd : ∀ j, (W j).PosSemidef
  rank : (∑ j, ((Q j).rank:ℝ)) ≤ 4*d
  weight : (∑ j, (W j).frobeniusNorm^2) ≤ 1
  phase : ∀ j a, ‖ζ j a‖ = 1
  leak : (∑ j, ((1-Q j)*W j).frobeniusNorm^2) ≤ err k
  move : ∀ a ∈ V.sets T, (∀ z ∈ Z, Commute a z) →
    (∑ j, (U a*W j-W j*U a).frobeniusNorm^2) ≤ err k
  approx : ∀ a ∈ Z, (∑ j, (U a*W j-ζ j a • W j).frobeniusNorm^2) ≤ err k
  apart : ∀ a ∈ Z, ∀ c ∈ Z, a ≠ c →
    δ^2/100 ≤ ∑ j, (W j).frobeniusNorm^2*‖ζ j a-ζ j c‖^2

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I] {V : BallSystem G}
    {U : G →* Matrix I I ℂ} {ρ : Matrix I I ℂ} {k d T δ : ℝ} {Z : Finset G}

theorem Data.bundle (h : Data V U ρ k d T δ) (Z : Finset G)
    (comm : ∀ x ∈ Z, ∀ y ∈ Z, Commute x y) (sub : Z ⊆ V.sets T)
    (diff : ∀ x ∈ Z, ∀ y ∈ Z, x⁻¹*y ∈ V.sets T) :
    ∃ (W : G →* Matrix I I ℂ) (J : Type) (_ : Fintype J), Nonempty (Bundle V Z k d T δ W J) := by
  obtain ⟨W,σ,p,data,un,diag⟩ := h.diagonal Z comm
  have diag_move (x : Z) : (CFC.sqrt σ*Matrix.diagonal (p x)-
      Matrix.diagonal (p x)*CFC.sqrt σ).frobeniusNorm ≤ 1/(k^1000)^300 := by
    rw [← diag]
    exact (data.move x (sub x.property)).trans h.cost
  obtain ⟨J,ft,b,Q,z,same,proj,rank,phase,off,leak,close⟩ :=
    Quantum.blocks σ data.st p un h.scales.1 data.rank h.scales.2 diag_move
  let ζ (j : J) (a : G) := if ha : a ∈ Z then z j ⟨a,ha⟩ else 1
  have unit (j : J) (a : G) : ‖ζ j a‖ = 1 := by
    unfold ζ
    split
    · exact phase _ _
    exact norm_one
  have fits (a : G) (ha : a ∈ Z) :
      (∑ j, (W a*(mask b j*CFC.sqrt σ)-ζ j a • (mask b j*CFC.sqrt σ)).frobeniusNorm^2)
      ≤ err k := by
    rw [show W a = Matrix.diagonal (p ⟨a,ha⟩) from diag ⟨a,ha⟩,costs data.st _ b (fun j => ζ j a)]
    simp only [ζ,dite_eq_left ha]
    exact close _
  have control (a : G) (c : ∀ z ∈ Z, Commute a z) : ∀ j, Commute (W a) (mask b j) := by
    refine respects (p := p) same (fun x => ?_)
    rw [← diag]
    exact (c _ x.property).map W
  refine ⟨W,J,ft,⟨⟨data.uni,h.big,h.dp,h.gap,h.small,Q,piece σ b,ζ,proj,piece_psd σ b,rank,
    piece_sum data.st b,unit,?_,?_,?_,?_⟩⟩⟩
  · have c := (mul_le_mul_of_nonneg_left leak (by norm_num : (0:ℝ) ≤ 2)).trans
      (h.limit (by decide))
    exact le_trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
      ((mul_le_mul_of_nonneg_left (leak_cost σ b Q) (by norm_num : (0:ℝ) ≤ 2)).trans c)
  · intro a ha com
    exact (move_cost σ b (control a com)).trans
      ((pow_le_pow_left₀ (frobeniusNorm_nonneg _) (data.move a ha) 2).trans data.single_loss)
  · exact fun a ha => (piece_cost σ b (fun j => ζ j a) (W a)).trans (fits a ha)
  · intro a ha c hc ne
    exact data.apart b ne (diff a ha c hc) (control _ (comm _ ha)) (control _ (comm _ hc))
      (fun j => ζ j a) (fun j => ζ j c) (fun _ => unit _ _) (fun _ => unit _ _)
      (fits _ ha) (fits _ hc) ((mul_le_mul_of_nonneg_left off (by norm_num : (0:ℝ) ≤ 2)).trans
        (h.limit (by decide)))

end BabaiDiameter.LogLog.Packing.Spectral
