import BabaiDiameter.LogLog.RecordsLarge
import BabaiDiameter.LogLog.ExternalTest
import BabaiDiameter.LogLog.SubgroupBill

/-! Form a symmetric table on which every shifted test takes values in
the next table. Richness is preserved by translating the test alphabet. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical
namespace Records
variable {s : Scales} {f h : Frame s} {A E F T : Finset f.Q}

def slice (A E F : Finset f.Q) :=
  (ball A (2*(s.count:ℝ)+6)).filter (fun u => ∀ g ∈ F, g⁻¹*u*g ∈ E)

theorem slice_sub : slice A E F ⊆ ball A (2*(s.count:ℝ)+6) :=
  Finset.filter_subset _ _

theorem slice_unit (e1 : 1 ∈ E) : 1 ∈ slice A E F :=
  Finset.mem_filter.mpr ⟨one_ball _ _,fun g _ => by simpa using e1⟩

theorem slice_symm (es : ∀ u ∈ E, u⁻¹ ∈ E) : ∀ u ∈ slice A E F, u⁻¹ ∈ slice A E F := by
  intro u hu
  obtain ⟨len,h⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨mem_ball_inv len,fun g hg => by simpa [mul_assoc] using es _ (h g hg)⟩

theorem slice_fits (w : World s) :
    2*(s.count:ℝ)+6 ≤ 8*s.W^5 := by
  have n := w.count_small.trans (pow_le_pow_right₀ s.W1 (by decide : 2 ≤ 5))
  linarith only [n,one_le_pow₀ (n:=5) s.W1]

theorem slide_limit (w : World s) : s.W^5/10 + (s.count:ℝ) ≤ s.W^5 := by
  have aux : 10 ≤ s.W^3 := (le_trans (by norm_num) s.W_large).trans
    (le_self_pow₀ s.W1 (by decide))
  linarith only [mul_le_mul_of_nonneg_right aux (pow_nonneg s.Wp.le 2),
    w.count_small, Nat.cast_nonneg (α:=ℝ) s.count]

theorem slide (w : World s) (sub : F ⊆ ball A (s.W^5/10)) (num : (F.card:ℝ) ≤ s.W^10)
    {σ : ℝ} (rich : ∀ D : Finset f.Q, D ⊆ ball A (s.W^5) → (D.card:ℝ) ≤ s.W^13 →
      ∃ V : Finset f.Q, V ⊆ ball A 6 ∧ σ ≤ log (V.card:ℝ) ∧
        ∀ u ∈ V, ∀ g ∈ D, g*u*g⁻¹ ∈ E) :
    ∀ D : Finset f.Q, D ⊆ ball A (s.count:ℝ) → D.card ≤ s.count →
      ∃ V : Finset f.Q, V ⊆ ball A 6 ∧ σ ≤ log (V.card:ℝ) ∧
        ∀ u ∈ V, ∀ g ∈ D, g*u*g⁻¹ ∈ slice A E F := by
  intro D small bound
  let P := (F ×ˢ D).image (fun p => p.1⁻¹*p.2)
  have inc : P ⊆ ball A (s.W^5) := by
    intro x hx
    obtain ⟨⟨g,d⟩,h,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hg,hd⟩ := Finset.mem_product.mp h
    exact ball_mono (slide_limit w) (mem_ball_mul (by have := s.Wp; positivity)
      (Nat.cast_nonneg _) (mem_ball_inv (sub hg)) (small hd))
  have cost : (P.card:ℝ) ≤ s.W^13 := by
    apply (Nat.cast_le.mpr (Finset.card_image_le (s:=F ×ˢ D)
      (f:=fun p => p.1⁻¹*p.2))).trans
    rw [Finset.card_product,Nat.cast_mul]
    have n := (Nat.cast_le.mpr bound).trans w.count_small
    apply (mul_le_mul num n (Nat.cast_nonneg _) (pow_nonneg s.Wp.le _)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ s.W1 (by decide)
  obtain ⟨V,v,keep,stay⟩ := rich P inc cost
  refine ⟨V,v,keep,?_⟩
  intro u hu g hg
  refine Finset.mem_filter.mpr ⟨(wordBalls A).conjugate
    (Nat.cast_nonneg s.count) (by norm_num : (0:ℝ) ≤ 6) (small hg) (v hu),?_⟩
  intro z hz
  have mem : z⁻¹*g ∈ P := Finset.mem_image.mpr ⟨(z,g),Finset.mem_product.mpr ⟨hz,hg⟩,rfl⟩
  rw [show z⁻¹*(g*u*g⁻¹)*z = (z⁻¹*g)*u*(z⁻¹*g)⁻¹ by group]
  exact stay u hu _ mem

end Records
end BabaiDiameter.LogLog
