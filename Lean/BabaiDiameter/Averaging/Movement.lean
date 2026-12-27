import BabaiDiameter.Averaging.Stage

/-! Converting the near-projection estimate into small mean displacement. -/
set_option autoImplicit false
namespace BabaiDiameter.Testing
open Matrix Real Finset HS Averaging Conjugacy
variable {G I J K : Type*} [Group G] [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
  {V : BallSystem G} {s : Scale} {R : ℝ} {T : Tests V s R}
  {M : G → Matrix I I ℂ} {γ : Matrix I J ℂ} {t p η : ℝ} {ρ : Law (Law G)}

theorem pair_move (h : LocalModel (V.sets R) s.ε M) {a b : G}
    (ha : a ∈ V.sets R) (hb : b ∈ V.sets R) (hd : a⁻¹*b ∈ V.sets R)
    {A : Matrix I K ℂ} (le : A.frobeniusNorm ≤ 1) :
    dot (M a*A) (M b*A) ≤ dot A (M (a⁻¹*b)*A) + s.ε := by
  rw [dot_adj,← Matrix.mul_assoc]
  apply sub_le_iff_le_add'.mp
  rw [← dot_sub]
  exact (dot_le _ _).trans ((mul_le_of_le_one_left (frobeniusNorm_nonneg _) le).trans
    (op_delta (h.diff_approx ha hb hd) le))

namespace Stage
variable (a : Stage T M γ t p η ρ) {A : Matrix I K ℂ}
include a

theorem op_compare (le : A.frobeniusNorm ≤ 1) :
    dot A (op ρ M*A) ≤ (differences ρ).ex (fun z => dot A (M z*A)) + s.ε := by
  rw [value,differences,Law.ex_bind]
  have e : ∀ μ ∈ ρ.support, (avg μ M*A).frobeniusNorm^2 ≤
      (diffLaw μ).ex (fun z => dot A (M z*A)) + s.ε := by
    intro μ hμ
    rw [avg_mul,avg_identity,diffLaw,Law.ex_map]
    have r (w : G × G) (hw : w ∈ (μ.prod μ).support) :
        dot (M w.1*A) (M w.2*A) ≤ dot A (M (w.1⁻¹*w.2)*A) + s.ε := by
      obtain ⟨l,r⟩ := Law.mem_support_prod.mp hw
      have d : w.1⁻¹*w.2 ∈ (differences ρ).support :=
        Law.mem_support_bind.mpr ⟨μ,hμ,Law.mem_support_map.mpr ⟨w,hw,rfl⟩⟩
      exact pair_move a.e.model (T.triple_dom ((a.pack hμ).sub l))
        (T.triple_dom ((a.pack hμ).sub r)) (T.six_dom (a.range d)) le
    exact (Law.ex_mono_support _ r).trans_eq (by rw [Law.ex_add,Law.ex_const])
  exact (ρ.ex_mono_support e).trans_eq (by rw [Law.ex_add,Law.ex_const])

theorem movement (le : A.frobeniusNorm ≤ 1) :
    (differences ρ).ex (fun z => (M z*A-A).frobeniusNorm^2) ≤
      2*(A.frobeniusNorm^2-dot A (op ρ M*A)) + 2*s.ε := by
  have eq (z : G) (hz : z ∈ (differences ρ).support) :
      (M z*A-A).frobeniusNorm^2 = 2*A.frobeniusNorm^2 - 2*dot A (M z*A) := by
    rw [HS.sub_sq,a.e.model.act (T.six_dom (a.range hz)),dot_swap]
    ring
  rw [Law.ex_congr_support _ eq,Law.ex_sub,Law.ex_const,Law.ex_const_mul]
  linarith only [a.op_compare le]

theorem part_movement (le : A.frobeniusNorm ≤ 1) :
    (differences ρ).ex (fun z => (M z*(op ρ M*A)-op ρ M*A).frobeniusNorm^2) ≤
      2*(dot A (op ρ M*A)-(op ρ M*A).frobeniusNorm^2) + 2*s.ε := by
  apply (a.movement ((a.valid.norm_le A).trans le)).trans
  linarith only [gap ρ M A]

end Stage
end BabaiDiameter.Testing
