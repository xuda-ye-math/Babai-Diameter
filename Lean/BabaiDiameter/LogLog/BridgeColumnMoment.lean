import BabaiDiameter.LogLog.BridgeProxy
import BabaiDiameter.LogLog.DepthData
import Shared.Probability.Events

/-! Reverse the last step at each possible endpoint. The exponential
moment at a fixed endpoint is controlled by the proxy. Summing over
endpoints instead exposes the forward drift. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Bridge
open Real Vtlean.NonVN
open scoped RealInnerProductSpace

namespace Column

variable {G ι : Type} [Group G]

theorem jensen (μ : Law ι) (f : ι → ℝ) :
    exp (μ.ex f) ≤ μ.ex (fun i => exp (f i)) := by
  have h := μ.ex_mono (fun i => add_one_le_exp (f i - μ.ex f))
  simp only [Law.ex_add,Law.ex_const,Law.ex_sub,sub_self,zero_add,exp_sub,Law.ex_div_const] at h
  simpa only [one_mul] using (le_div_iff₀ (exp_pos _)).mp h

def moment (μ : Law ι) (y : ι → G) (f : G → ι → ℝ) : ℕ → G → ℝ
  | 0, _ => 1
  | k+1, z => μ.ex fun i => exp (f z i) * moment μ y f k (z * (y i)⁻¹)

variable (μ : Law ι) (y : ι → G) (f : G → ι → ℝ)

theorem nonneg (k : ℕ) (z : G) : 0 ≤ moment μ y f k z := by
  induction k generalizing z with
  | zero => rw [moment]; exact zero_le_one
  | succ k ih =>
    rw [moment]
    exact μ.ex_nonneg _ fun i => mul_nonneg (exp_nonneg _) (ih _)

theorem upper {c : ℝ} (fixed : ∀ z, μ.ex (fun i => exp (f z i)) ≤ exp c)
    (k : ℕ) (z : G) : moment μ y f k z ≤ exp (k*c) := by
  induction k generalizing z with
  | zero => simp only [moment,Nat.cast_zero,zero_mul,exp_zero,le_refl]
  | succ k ih =>
    rw [moment,Nat.cast_succ,add_mul,one_mul,exp_add,mul_comm]
    apply (μ.ex_mono fun i => mul_le_mul_of_nonneg_left
      (ih (z * (y i)⁻¹)) (exp_nonneg (f z i))).trans
    rw [Law.ex_mul_const]
    exact mul_le_mul_of_nonneg_right (fixed _) (exp_nonneg _)

variable {B : Finset G} (mem : ∀ i, y i ∈ B)

include mem in
theorem reindex (k : ℕ) (i : ι) :
    ∑ p ∈ ball B k, exp (f (p * y i) i) * moment μ y f k p ≤
      ∑ z ∈ ball B ((k+1:ℕ):ℝ), exp (f z i) * moment μ y f k (z * (y i)⁻¹) := by
  classical
  apply Finset.sum_le_sum_of_injOn (fun p => p * y i) (mul_left_injective _).injOn
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    rw [Nat.cast_add,Nat.cast_one]
    exact mem_ball_mul (Nat.cast_nonneg _) zero_le_one hp (subset_ball le_rfl (mem i))
  · intro p _
    rw [mul_inv_cancel_right]
  intro z _ _
  exact mul_nonneg (exp_nonneg _) (nonneg _ _ _ _ _)

include mem in
theorem lower {v : ℝ} (k : ℕ)
    (drift : ∀ p ∈ ball B k, v ≤ μ.ex (fun i => f (p * y i) i)) :
    exp (k*v) ≤ ∑ z ∈ ball B k, moment μ y f k z := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,exp_zero]
    apply le_trans _ (Finset.single_le_sum (fun z _ => nonneg μ y f 0 z) (one_ball B 0))
    rw [moment]
  | succ k ih =>
    have sub := ball_mono (S:=B) (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_succ k))
    have base := ih (fun p hp => drift p (sub hp))
    rw [Nat.cast_succ,add_mul,one_mul,exp_add,mul_comm]
    apply (mul_le_mul_of_nonneg_left base (exp_nonneg _)).trans
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ p ∈ ball B k, μ.ex (fun i => exp (f (p*y i) i) * moment μ y f k p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Law.ex_mul_const]
        exact mul_le_mul_of_nonneg_right
          ((exp_le_exp.mpr (drift p (sub hp))).trans (jensen μ _)) (nonneg _ _ _ _ _)
      _ ≤ _ := by
        simp only [moment]
        rw [← Law.ex_sum,← Law.ex_sum]
        apply μ.ex_mono
        simpa only [Nat.cast_succ] using reindex μ y f mem k

include mem in
theorem compare {v c : ℝ} (k : ℕ)
    (fixed : ∀ z, μ.ex (fun i => exp (f z i)) ≤ exp c)
    (drift : ∀ p ∈ ball B k, v ≤ μ.ex (fun i => f (p * y i) i)) :
    (k:ℝ)*v ≤ log ((ball B k).card:ℝ) + k*c := by
  have pos : 0 < ((ball B k).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1,one_ball _ _⟩)
  have h := (lower μ y f mem k drift).trans
    (Finset.sum_le_sum fun z _ => upper μ y f fixed k z)
  rw [Finset.sum_const,nsmul_eq_mul,← exp_log pos,← exp_add] at h
  exact exp_le_exp.mp h

end Column
end BabaiDiameter.LogLog.Bridge
