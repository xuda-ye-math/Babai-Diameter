import BabaiDiameter.LogLog.Mother

/-! Existence of the fixed model at the original scale. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Matrix Vtlean.NonVN Subgroup
open scoped Classical
namespace Mother
variable (s : Scales)

set_option maxRecDepth 8192

theorem test_element : ∃ w ∈ s.original.sets (radius s), w ≠ 1 := by
  by_contra! h
  have a : (s.a.A:Set s.a.G) ⊆ (⊥ : Subgroup s.a.G) := fun x hx =>
    mem_bot.mpr (h x (subset_ball (one_le_pow₀ s.P1) hx))
  exact bot_ne_top (top_unique (s.a.good.generates.ge.trans (closure_le _ |>.mpr a)))

theorem exists_model (large : 10^600 ≤ s.q) : Nonempty (Mother s) := by
  obtain ⟨d,M,h,model,sep⟩ := original s large
  have sim : Trace.LocalTests s.original Trace.tests (reach s) (Ω s) :=
    fun x _ u z _ v => s.hits _ x u z v
  let c := s.original.sets (radius s * (Z s:ℝ)^1500)
  have vol : log (c.card:ℝ) ≤ Z s :=
    (size s c ⟨1,one_ball _ _⟩).trans (mark_le s)
  obtain ⟨w,hw,nw⟩ := test_element s
  obtain ⟨I,f,d',N,_,limit,loc,_,gap,_⟩ := trace_gap model sep (Z_large s large)
    (dimension s h) (precision s) (pow_nonneg s.Pp.le _) (range s)
    (s.original.mono (domain s)) vol sim hw nw
  apply inflate (loc.relax (fine s)) gap
  have t := Nat.cast_le (α:=ℝ) |>.mpr limit
  rw [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at t
  linarith only [t,h]

end Mother
end BabaiDiameter.LogLog
