import BabaiDiameter.LogLog.QuantumBlocksMain
import BabaiDiameter.LogLog.PackingLayer
import BabaiDiameter.LogLog.PackingPhaseLow

/-! One-block phase records for vectors and matrices of central commutators. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Packing
open Matrix
open scoped Classical commutatorElement ComplexOrder

theorem phases {G I A B : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    {k : ℝ} (big : 10^30 ≤ k) (ac : (Fintype.card A:ℝ) ≤ k) (bc : (Fintype.card B:ℝ) ≤ k)
    (Y : Finset G) (ne : Y.Nonempty) (x : A → G) (z : B → G) (f : G → A → B → G)
    (shape : (∀ y i j, f y i j = ⁅y,z j⁆) ∨ (∀ y i j, f y i j = ⁅y*x i*y⁻¹,z j⁆))
    (central : ∀ y ∈ Y, ∀ i j, (∀ a, Commute (f y i j) (x a)) ∧
      (∀ b, Commute (f y i j) (z b)) ∧ ∀ g ∈ Y, Commute (f y i j) g)
    (S Q : Matrix I I ℂ) (psd : S.PosSemidef) (unit : S.frobeniusNorm = 1)
    (proj : IsStarProjection Q) (rpos : 0 < Q.rank)
    (leak : ((1-Q)*S).frobeniusNorm ≤ 1/k^100)
    (comm : ∀ b, b ∈ Y ∨ b ∈ Set.range x ∨ b ∈ Set.range z →
      (U b*S-S*U b).frobeniusNorm ≤ 1/k^100)
    (ζ : G → ℂ) (phase : ∀ a, ‖ζ a‖ = 1)
    (err : ∀ y ∈ Y, ∀ i j, (U (f y i j)*S-ζ (f y i j) • S).frobeniusNorm ≤ 1/k^100) :
    ∃ (C : Type) (_ : Fintype C) (c : G → C),
      Real.log ((Y.image c).card:ℝ) ≤ 10^10*(Q.rank:ℝ) ∧
      ∀ y ∈ Y, ∀ t ∈ Y, c y = c t → ∀ i j, ‖ζ (f y i j)-ζ (f t i j)‖ ≤ 1/k^10 := by
  let p := fun y i j => ζ (f y i j)
  change PhaseRows.Records Y p k Q.rank
  rcases le_total (Q.rank:ℝ) (k^4) with small | large
  · have model : PhaseRows.Model U S Q k := ⟨uni,big,psd,unit,proj,small,leak⟩
    have entries : PhaseRows.Entries U S k Y x z f ζ := ⟨shape,central,comm,phase,err⟩
    exact entries.low model ne rpos ac
  · exact PhaseRows.high ne big ac bc large (fun _ _ _ => phase _)

end BabaiDiameter.LogLog.Packing
