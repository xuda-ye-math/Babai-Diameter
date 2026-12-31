import BabaiDiameter.LogLog.Mother
import BabaiDiameter.LogLog.QuantumTwirlComm

/-! The restriction to a controlled subgroup supplies a word metric
at scale P^10. Its test words and the averaging law stay inside the
domain of the mother model. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Vtlean.NonVN
open scoped ComplexOrder MatrixOrder Classical

namespace Count

variable {s : Scales}

variable (d : Mother s) (L : Subgroup s.a.G)

def letters := (s.original.restrict L).sets ((s.P:ℝ)^10)

theorem admissible (ctl : Layers.Controlled s.original ((s.P:ℝ)^10) L) :
    Admissible (letters L) := by
  obtain ⟨T,gen,sub⟩ := Retention.inside ctl (le_refl L)
  rw [Subgroup.subgroupOf_self] at gen
  exact ⟨(s.original.restrict L).one (by positivity),fun _ h => (s.original.restrict L).inv h,
    top_unique (gen ▸ Subgroup.closure_mono sub)⟩

theorem deep (h : Deep s.B L) : Deep s.B (⊤ : Subgroup L) := by
  rw [deep_iff]
  apply Subgroup.map_injective L.subtype_injective
  rw [residual_subtype,Subgroup.map_top,Subgroup.range_subtype,deep_iff.mp h]

theorem words {m b : ℕ} (mb : m+10 ≤ b) {x : L} (hx : x ∈ ball (letters L) ((s.P:ℝ)^m)) :
    x.val ∈ s.original.sets ((s.P:ℝ)^b) := by
  have h := (s.original.restrict L).words (by positivity) (by positivity)
    (Finset.Subset.refl (letters L)) hx
  rw [← pow_add] at h
  exact s.original.mono (pow_le_pow_right₀ s.P1 mb) (s.original.mem_restrict.mp h)

theorem precision {m : ℕ} (h : m ≤ 10^7) :
    1/(s.P:ℝ)^(10^7:ℕ) ≤ 1/(s.P:ℝ)^m :=
  one_div_le_one_div_of_le (pow_pos s.Pp _) (pow_le_pow_right₀ s.P1 h)

theorem restriction :
    LocalModel (ball (letters L) ((s.P:ℝ)^100)) (1/(s.P:ℝ)^100) (fun x => d.M x.val) ∧
    Gap (ball (letters L) ((s.P:ℝ)^100)) (1/10^242) (fun x => d.M x.val) := by
  have sub {x : L} (hx : x ∈ ball (letters L) ((s.P:ℝ)^100)) :
      x.val ∈ s.original.sets ((s.P:ℝ)^(10^7:ℕ)) := words L (by decide) hx
  refine ⟨⟨inferInstance,by positivity,one_ball _ _,fun _ h => mem_ball_inv h,
    fun _ _ => d.unit _,d.model.identity,fun _ h => d.model.adjoint _ (sub h),?_⟩,?_⟩
  · intro x hx y hy hxy
    exact (d.model.approx _ (sub hx) _ (sub hy) (sub hxy)).trans (precision (by decide))
  intro x hx ne
  exact d.gap _ (sub hx) fun h => ne (Subtype.ext h)

theorem multiply {x y : s.a.G} (hx : x ∈ s.original.sets ((s.P:ℝ)^110))
    (hy : y ∈ s.original.sets ((s.P:ℝ)^110)) :
    (d.M (x*y) - d.M x * d.M y).opNorm ≤ 1/(s.P:ℝ)^10 := by
  have sub := s.original.mono (pow_le_pow_right₀ s.P1 (by decide : 110 ≤ 10^7))
  have h : (s.P:ℝ)^110 + (s.P:ℝ)^110 ≤ (s.P:ℝ)^(10^7:ℕ) := by
    apply le_trans _ (pow_le_pow_right₀ s.P1 (by decide : 110+1 ≤ 10^7))
    rw [pow_succ' _ 110,← two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [s.P_large]) (by positivity)
  exact (d.model.approx _ (sub hx) _ (sub hy)
    (s.original.mono h (s.original.mul (by positivity) (by positivity) hx hy))).trans
      (precision (by decide))

theorem ordered {x z : s.a.G} (hx : x ∈ s.original.sets ((s.P:ℝ)^100))
    (hz : z ∈ s.original.sets ((s.P:ℝ)^110)) (comm : Commute x z) :
    ((d.M z)ᴴ * d.M x - d.M x * (d.M z)ᴴ).opNorm ≤ 2/(s.P:ℝ)^10 := by
  have e := d.model.adjoint z (s.original.mono (pow_le_pow_right₀ s.P1 (by decide)) hz)
  have xh := s.original.mono (pow_le_pow_right₀ s.P1 (by decide : 100 ≤ 110)) hx
  have zh := s.original.inv hz
  rw [← e]
  apply (opNorm_sub_le_add_sub _ (d.M (z⁻¹*x)) _).trans
  rw [opNorm_sub_comm _ (d.M (z⁻¹*x))]
  have b := multiply d xh zh
  rw [comm.inv_right.eq] at b
  exact (add_le_add (multiply d zh xh) b).trans_eq (by ring)

end Count
end BabaiDiameter.LogLog.Quantum
