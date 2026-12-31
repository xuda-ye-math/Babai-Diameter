import BabaiDiameter.LogLog.QuantumCountLocal
import BabaiDiameter.LogLog.QuantumCountScale
import BabaiDiameter.LogLog.QuantumCommon

/-! Each deep subgroup contributes one common register. Conjugation by a
slowly growing ball nearly commutes with the selected words and with the
support of the inner averaging law. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

namespace Count

variable {s : Scales}

variable (large : 10^600 ≤ s.q) (d : Mother s) (L : Subgroup s.a.G)

include large in
theorem translate :
    ∃ μ : Law s.a.G, (∀ z ∈ μ.support, z ∈ L ∧ z ∈ s.original.sets ((s.P:ℝ)^110)) ∧
    ∀ x ∈ L, x ∈ s.original.sets ((s.P:ℝ)^100) →
      statDist (μ.map (fun z => x*z)) μ ≤ 1/(s.P:ℝ)^7 := by
  have big : 10^30 ≤ (s.P:ℝ) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 30 ≤ 600)).trans
      (large.trans (s.q_le.trans (s.ℓ_le.trans s.W_le_P)))
  obtain ⟨t,_,upper,h,dist⟩ := translation s.original L big (s.a.card_le.trans s.X_bound)
  refine ⟨unifOn _ h,?_,dist⟩
  intro z hz
  rw [support_unifOn] at hz
  obtain ⟨m,b⟩ := subgroupBall_mem.mp hz
  exact ⟨m,s.original.mono upper b⟩

variable [NeZero (testCount s)]

include large in
set_option maxRecDepth 4096 in
theorem label (ne : L ≠ ⊥) (deepL : Deep s.B L)
    (ctl : Layers.Controlled s.original ((s.P:ℝ)^10) L) :
    ∃ (x : Fin (testCount s) → s.a.G) (μ : Law s.a.G),
      (∀ a, x a ∈ L ∧ x a ∈ s.original.sets ((s.P:ℝ)^100)) ∧
      (∀ z ∈ μ.support, z ∈ L ∧ z ∈ s.original.sets ((s.P:ℝ)^110)) ∧
      1/(10*10^243)*log (testCount s) ≤
        entropy (twirl μ (fun z => (d.M z)ᴴ) (commonOmega (fun a => d.M (x a)))) -
          entropy (commonOmega (fun a => d.M (x a))) := by
  let _ : Nontrivial L := (Subgroup.nontrivial_iff_ne_bot _).mpr ne
  obtain ⟨model,gap⟩ := restriction d L
  obtain ⟨x,ν,B,short,supp,pos,op,mass,low⟩ := word_selection large (letters L) (admissible L ctl)
    (deep L deepL) (Retention.restrict_size L (s.a.card_le.trans s.XY))
    (fun y => d.M y.val) (fun y => d.unit y.val) d.hi model gap
  obtain ⟨μ,small,dist⟩ := translate large L
  have hx (a) : (x a).val ∈ s.original.sets ((s.P:ℝ)^100) := words L (by decide) (short a)
  refine ⟨fun a => (x a).val,μ,fun a => ⟨(x a).property,hx a⟩,small,?_⟩
  have ux (a) := d.unit (x a).val
  rw [common_entropy ux]
  obtain ⟨lo,_,_,big⟩ := count_specs large
  have test (Q : Matrix (Fin (testCount s) × d.I) (Fin (testCount s) × d.I) ℂ)
      (p : 0 ≤ Q) (q : Q ≤ 1) (y : L) (hy : y.val ∈ s.original.sets ((s.P:ℝ)^100)) :
      (twirl μ d.M Q * hat (d.M y.val) - hat (d.M y.val) * twirl μ d.M Q).opNorm ≤
        2*(1/(s.P:ℝ)^10) + 2*(1/(s.P:ℝ)^7) :=
    twirl_comm (d.unit y.val) d.unit (dist _ y.property hy)
      (fun z hz => multiply d (s.original.mono (pow_le_pow_right₀ s.P1 (by decide)) hy)
        (small z hz).2) p q
  have gain := common_gain (Y:=L) (k:=testCount s) (C:=10^243)
    (u:=2*(1/(s.P:ℝ)^10) + 2*(1/(s.P:ℝ)^7)) ν μ (fun y => d.M y.val) d.M
    (fun a => d.M (x a).val) B (fun y => d.unit y.val) d.unit ux pos op
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)) mass low
    (fun Q p q => ⟨fun a => test Q p q _ (hx a),
      fun y hy => test Q p q y (words L (by decide) (supp hy))⟩)
    (le_trans (by decide : 2 ≤ 100) lo) (by positivity) (price large) big
  exact gain.le

end Count
end BabaiDiameter.LogLog.Quantum
