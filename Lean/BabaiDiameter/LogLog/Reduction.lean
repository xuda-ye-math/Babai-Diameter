import BabaiDiameter.LogLog.Statement
import BabaiDiameter.Classification.Equivalence

/-! Reduction to the uniform estimate for concrete simple Lie-type carriers. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog
open Real
universe u

theorem indexed_of_diameter (h : LogLogDiameter.{u}) : IndexedDiameter := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro i f si na
  let e : i.Group ≃* ULift.{u} i.Group := MulEquiv.ulift.symm
  let _ : IsSimpleGroup (ULift.{u} i.Group) := e.symm.isSimpleGroup
  exact DiameterAt.pullback e (h _ (noncomm_image e na))

private theorem le_div_mul_of_pos_of_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : b ≤ c) :
    a ≤ a / b * c :=
  (div_mul_cancel₀ a hb.ne').symm.le.trans (mul_le_mul_of_nonneg_left h (div_nonneg ha hb.le))

variable {G : Type u} [Group G] [Finite G] [IsSimpleGroup G] (na : ¬ IsMulCommutative G)
include na

theorem of_order_bound {B : ℝ} (h : log (Nat.card G : ℝ) ≤ B) :
    DiameterAt (B / log (log 3)) G := by
  intro S gen
  obtain ⟨dp,dn⟩ := diam_range gen
  have pos := loglog_pos (X:=3) le_rfl
  have sz := (log_le_log dp (Nat.cast_le.mpr dn.le)).trans h
  have bp : 0 ≤ B := (log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)).trans h
  apply (log_le_iff_le_exp dp).mp
  apply sz.trans
  exact le_div_mul_of_pos_of_le (by positivity) pos (height_min (le_scale na))

theorem of_polynomial {b : ℕ}
    (h : ∀ S : Set G, Subgroup.closure S = ⊤ →
      (SimpleGraph.mulCayley S).diam ≤ scale (Nat.card G) ^ b) :
    DiameterAt ((b : ℝ) / log (log 3)) G := by
  intro S gen
  have dp := (diam_range gen).1
  have x := le_scale na
  have pos := loglog_pos (X:=3) le_rfl
  have hn : (0 : ℝ) ≤ log (scale (Nat.card G)) := by linarith [one_lt_log x]
  have bnd := log_le_log dp (Nat.cast_le.mpr (h S gen))
  rw [Nat.cast_pow, log_pow] at bnd
  apply (log_le_iff_le_exp dp).mp
  apply bnd.trans
  unfold height
  rw [mul_left_comm]
  rw [mul_comm (b:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hn
  exact le_div_mul_of_pos_of_le (by positivity) pos (loglog_min x)

omit na in
theorem of_indexed (cfsg : TauCeti.ClassificationStatement.{0}) (h : IndexedDiameter) :
    LogLogDiameter.{u} := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨b,alt⟩ := alternating_branch_uniform.{u}
  let K := max C (max ((b : ℝ) / log (log 3)) (log (sporadicMaximum : ℝ) / log (log 3)))
  have c : C ≤ K := le_max_left ..
  refine ⟨K,hC.trans_le c,?_⟩
  intro T g f s nc
  rcases nonabelian_cases cfsg T nc with ⟨n,hn,⟨e⟩⟩ | ⟨i,⟨e⟩⟩ | ⟨j,⟨e⟩⟩
  · exact DiameterAt.mono nc (le_max_of_le_right (le_max_left ..))
      (of_polynomial nc (alt T n hn e))
  · let _ : Finite i.Group := Finite.of_equiv T e.toEquiv
    let _ : IsSimpleGroup i.Group := e.symm.isSimpleGroup
    exact DiameterAt.mono nc c (DiameterAt.pullback e (h i (noncomm_image e nc)))
  · have size : Nat.card T ≤ sporadicMaximum := by
      rw [Nat.card_congr e.toEquiv]
      exact Finset.le_sup (f := fun j : TauCeti.SporadicName => Nat.card j.Group)
        (Finset.mem_univ j)
    exact DiameterAt.mono nc (le_max_of_le_right (le_max_right ..))
      (of_order_bound nc (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr size)))

omit na in
theorem diameter_iff_indexed (cfsg : TauCeti.ClassificationStatement.{0}) :
    LogLogDiameter.{u} ↔ IndexedDiameter := ⟨indexed_of_diameter,of_indexed cfsg⟩

end BabaiDiameter.LogLog
