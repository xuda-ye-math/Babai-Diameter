import BabaiDiameter.LogLog.QuantumEnsembleShift

/-! The ensemble law is obtained by conjugating the selected word by
an independent point of a slowly growing subgroup ball. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G : Type} [Group G] {P : ℝ}

def conjugationLaw (μ ν : Law G) : Law G := μ.bind fun g => ν.map fun z => g*z*g⁻¹

theorem conjugationLaw_shift (μ ν : Law G) (x : G) :
    (conjugationLaw μ ν).map (fun u => x*u*x⁻¹) =
      conjugationLaw (μ.map (fun g => x*g)) ν := by
  apply Law.ext'
  intro f
  simp only [conjugationLaw,Law.ex_map,Law.ex_bind,_root_.mul_inv_rev,mul_assoc]

theorem conjugationLaw_dist {μ : Law G} (ν : Law G) (x : G) {ε : ℝ}
    (h : statDist (μ.map (fun g => x*g)) μ ≤ ε) :
    statDist ((conjugationLaw μ ν).map (fun u => x*u*x⁻¹)) (conjugationLaw μ ν) ≤ ε := by
  rw [conjugationLaw_shift,statDist_le_iff]
  exact (statDist_le_iff.mp h).bind_left _

theorem hundred_le (large : 10^400 ≤ P) : 100 ≤ P := by
  have t : (10:ℝ)^2 ≤ P :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : (2:ℕ) ≤ 400)).trans large
  norm_num at t
  exact t

private theorem conjugate_length {m t : ℝ} (large : 10^400 ≤ P)
    (ht : t ≤ P^500000) (hm : m ≤ 5*P) :
    2*t + m*P^7 ≤ P^600000 := by
  have hp : 1 ≤ P := by linarith only [hundred_le large]
  have l : m*P^7 ≤ 5*P^500000 := by
    calc
      _ ≤ 5*P*P^7 := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = 5*P^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by decide)) (by norm_num)
  calc
    _ ≤ 7*P^500000 := by linarith only [ht,l]
    _ ≤ P*P^500000 := mul_le_mul_of_nonneg_right (by linarith only [hundred_le large])
      (pow_nonneg (zero_le_one.trans hp) _)
    _ ≤ _ := (pow_succ' P 500000).symm.le.trans (pow_le_pow_right₀ hp (by decide))

variable [Fintype G]

theorem ensemble_law (V : BallSystem G) (large : 10^400 ≤ P) (size : log (Nat.card G) ≤ P)
    (H D : Subgroup G) (normal : H ≤ Subgroup.normalizer (D:Set G))
    (gen : Layers.Controlled V (P^7) D) :
    ∃ τ : Law G,
      (∀ u ∈ τ.support, u ∈ D ∧ u ∈ V.sets (P^600000)) ∧
      (∀ x ∈ H, x ∈ V.sets (3*P^100000) →
        statDist (τ.map (fun u => x*u*x⁻¹)) τ ≤ 1/P^350000) ∧
      (∀ x ∉ Subgroup.centralizer (D:Set G),
        τ.pr (fun u => u ∈ Subgroup.centralizer ({x}:Set G)) ≤ 1/2) := by
  have hp : 1 ≤ P := by linarith only [hundred_le large]
  obtain ⟨A,sub,card,_,_,closure⟩ := gen.sparse (by positivity) size hp
  have span : Subgroup.closure {a | a ∈ A.toList} = D := by
    simpa only [Finset.mem_toList,Finset.setOfPred_mem] using closure
  have letters (a : G) (ha : a ∈ A.toList) : a ∈ D ∧ a ∈ V.sets (P^7) :=
    ⟨span ▸ Subgroup.subset_closure ha,sub (Finset.mem_toList.mp ha)⟩
  obtain ⟨t,lo,hi,ne,shift⟩ := ensemble_shift V H large size
  have ht : 0 ≤ t := (by positivity : 0 ≤ 3*P^100000).trans lo
  let μ := unifOn _ ne
  have supp (g : G) (hg : g ∈ μ.support) : g ∈ H ∧ g ∈ V.sets t := by
    apply subgroupBall_mem.mp
    rwa [show μ = _ from rfl,support_unifOn] at hg
  refine ⟨conjugationLaw μ (bitProducts A.toList),?_,?_,?_⟩
  · intro u hu
    obtain ⟨g,hg,h⟩ := Law.mem_support_bind.mp hu
    obtain ⟨z,hz,rfl⟩ := Law.mem_support_map.mp h
    obtain ⟨j,b⟩ := supp g hg
    obtain ⟨d,w⟩ := bitProducts_support (by positivity) letters z hz
    rw [Finset.length_toList] at w
    exact ⟨(Subgroup.mem_normalizer_iff.mp (normal j) z).mp d,
      V.mono (conjugate_length large hi card) (V.conjugate ht (by positivity) b w)⟩
  · exact fun x j b => conjugationLaw_dist _ x (shift _ j b)
  · intro x hx
    rw [conjugationLaw,Law.pr_bind]
    apply μ.ex_le_const_support
    intro g hg
    rw [Law.pr_map]
    exact bitProducts_conjugated normal span (supp g hg).1 hx

end BabaiDiameter.LogLog.Quantum
