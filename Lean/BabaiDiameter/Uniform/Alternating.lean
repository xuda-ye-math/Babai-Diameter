import BabaiDiameter.Uniform.Finite
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierAlternatingOutsideSix

/-! Uniform outer index for alternating groups, including degree six. -/
set_option autoImplicit false
namespace BabaiDiameter.Uniform
open FactorAction Real
variable {G H : Type*} [Group G] [Group H] {C D : ℝ} {b a n f p q d : ℕ}

open CFSG.ComponentClassification.CatalogueSchreierAlternating

noncomputable def six : ℕ := (inn (alternatingGroup (Fin 6))).index

theorem alternating [Finite G] (hb : 1 ≤ b) (hs : six ≤ b)
    (h : IsAlternatingCopy G) : Outer G b := by
  obtain ⟨n,hn,⟨e⟩⟩ := h
  by_cases h6 : n = 6
  · subst n
    exact (short_outer (G:=alternatingGroup (Fin 6)) hs).equiv e
  have dv : (inn G).index ∣ 2 :=
    outer_card_dvd_two_of_equiv_outside_six (by omega) e
  have t : ((inn G).index:ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_dvd (by decide) dv
  exact (t.trans (base G)).trans (le_self_pow₀ (by linarith [base G]) (by omega))

end BabaiDiameter.Uniform
