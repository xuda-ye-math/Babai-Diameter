import BabaiDiameter.LogLog.WindowBaseAlphabet
import BabaiDiameter.LogLog.WindowBaseCone

/-! The initial test vector and a sparse alphabet. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Vtlean.NonVN Matrix

theorem initial {G : Type} [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
    {k X : ℝ} {U : ℕ} {S : Finset G} (reg : Regime k X) (_large : 100 ≤ U)
    (le : (U : ℝ) ≤ X) (adm : Admissible S)
    (vol : Real.log ((ball S (radiusScale k X ^ 3000)).card : ℝ) ≤ (U : ℝ)) :
    (∃ v : G → ℝ, l2Norm v = 1 ∧ (∀ s ∈ S, displacement v s ≤ 3 / radiusScale k X ^ 1900) ∧
      (∀ g, displacement v g < 1 → g ∈ ball S (radiusScale k X ^ 1902))) ∧
    (∃ A : Finset G, A ⊆ S ∧ Admissible A ∧ (A.card : ℝ) ≤ 10 * X ∧
      S ⊆ ball A (⌈4 * X⌉₊ : ℝ)) :=
  ⟨Base.cutoff_initial reg adm (vol.trans le), Base.alphabet_initial reg adm (vol.trans le)⟩

end BabaiDiameter.LogLog.Window
