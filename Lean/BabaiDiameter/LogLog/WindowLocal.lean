import BabaiDiameter.LogLog.WindowModel

/-! Local models with a dimension bound in terms of the volume
at a controlled power of the scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Window
open Matrix Real Vtlean.NonVN
open scoped commutatorElement
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R : ℝ} {S A : Finset G} {v : G → ℝ} {r : ℕ}
variable {U q : ℕ} {v₀ : G → ℝ}

variable [Nontrivial G]

theorem precision {Q : ℝ} (q : 100000 ≤ Q) :
    (1/Q^6)^2 < 1 ∧ 4*(1/Q^6)^2 ≤ 1/Q^9 ∧
    1/20000 ≤ 1/10000 - (1/Q^6)^2 ∧ 1/Q^6+(1/Q^6)^2 ≤ 1/Q^5 := by
  have pos : 0 < Q := by linarith
  have one : 1 ≤ Q := by linarith
  have a : 1/Q^6 ≤ 1/100000 :=
    one_div_le_one_div_of_le (by norm_num) (q.trans (le_self_pow₀ one (by decide)))
  have b : (1/Q^6)^2 ≤ 1/Q^6 := pow_le_of_le_one (by positivity) (by linarith) (by decide)
  refine ⟨by linarith,?_,by linarith,?_⟩
  · rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_div_iff₀
      (by positivity) (by positivity),one_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (by linarith : 4 ≤ Q) (by positivity))
    rw [← pow_succ']
    exact pow_le_pow_right₀ one (by decide)
  apply le_trans (add_le_add le_rfl b)
  rw [← two_mul,← mul_div_assoc,mul_one,pow_succ Q 5,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

set_option maxRecDepth 8192

theorem local_model (reg : Regime k X) (tiny : selectionError k ≤ 1/10^20)
    (intX : ∃ N : ℕ, X = N) (large : 100 ≤ U) (pay : 1000*(U:ℝ)^2 ≤ X)
    (adm : Admissible S) (vol : volume k X S ≤ (U:ℝ))
    (ambient : log (Fintype.card G) ≤ exp X)
    (escape : ∀ x ∈ ball S (radiusScale k X ^ 2000), x ≠ 1 →
      ∃ y ∈ Subgroup.normalClosure ({x} : Set G), y ∉ ball S (radiusScale k X ^ 3000))
    (central : ∀ x ∈ ball S (radiusScale k X ^ 2000), x ≠ 1 →
      ∀ y ∈ ball S (radiusScale k X ^ 2000), y ≠ 1 →
        y ∉ Subgroup.centralizer (Subgroup.normalClosure ({x} : Set G) : Set G)) :
    ∃ (d : ℕ) (M : G → Matrix (Fin d) (Fin d) ℂ),
      (d:ℝ) ≤ 100001 + 200000 * volume k X S / (k * log X) ∧
      LocalModel S (1/radiusScale k X^9) M ∧ Separated S (1/20000) M ∧
      Lifted S (1/radiusScale k X^5) M := by
  obtain ⟨E,h,sp⟩ := projection reg tiny intX large pay adm vol ambient escape central
  obtain ⟨lt,pr,sep,l⟩ := precision (Q:=radiusScale k X) (by linarith only [reg.scale_large])
  obtain ⟨M,model,z,b⟩ := (regularAction G).lifted_projection adm h.projection h.nonzero
    lt h.almost sp
  exact ⟨_,M,(Nat.cast_le.mpr h.small.le).trans
    (rankThreshold_upper reg.parameter_positive Setup.volume_nonneg),
    model.relax pr,z.mono (Finset.Subset.refl _) sep,b.mono (Finset.Subset.refl _) l⟩

end BabaiDiameter.LogLog.Window
