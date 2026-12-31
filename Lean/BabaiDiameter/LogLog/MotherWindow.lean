import BabaiDiameter.LogLog.MotherScales

/-! The original window. Simplicity disposes of both local tests. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Matrix Vtlean.NonVN Subgroup
open scoped Classical
namespace Mother
variable (s : Scales)

set_option maxRecDepth 8192

theorem original (large : 10^600 ≤ s.q) :
    ∃ (d : ℕ) (M : s.a.G → Matrix (Fin d) (Fin d) ℂ),
      (d:ℝ) ≤ 400000*(s.a.Y:ℝ) ∧
      LocalModel (Ω s) (1/(Q s)^9) M ∧ Separated (Ω s) (1/20000) M := by
  have reg := access s large
  have vol : Window.volume k (X s) (Ω s) ≤ s.a.X :=
    size _ _ ⟨1,one_ball _ _⟩
  have amb : log (Fintype.card s.a.G : ℝ) ≤ exp (X s) := by
    rw [← Nat.card_eq_fintype_card]
    apply s.a.card_le.trans
    exact (s.X_bound.trans (le_self_pow₀ s.P1 (by decide : 4 ≠ 0))).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  have base : 100 ≤ s.a.X := Nat.cast_le (α:=ℝ) |>.mp (by
    push_cast
    linarith only [s.W_cube,le_self_pow₀ s.W1 (by decide : 3 ≠ 0),s.W_large])
  have intX : ∃ N : ℕ, X s = N := ⟨s.P^4,(Nat.cast_pow _ _).symm⟩
  have cen : Subgroup.center s.a.G = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
      (fun t => s.a.na (Subgroup.center_eq_top_iff.mp t))

  obtain ⟨z,hz⟩ := not_forall.mp (escape s large)
  have win := Window.local_model reg tiny intX base (cost s) (good s) vol amb
    (fun x _ nx => ⟨z,by rw [normal s x nx]; trivial,hz⟩)
    (fun x _ nx y _ ny => by
      rw [normal s x nx,coe_top,centralizer_univ,cen,mem_bot]
      exact ny)
  obtain ⟨d,M,le,h,p,_⟩ := win
  refine ⟨d,M,le.trans ?_,h,p⟩
  have vp := Window.Setup.volume_nonneg (S:=Ω s) (k:=k) (X:=X s)
  have lim : 1 ≤ k * log (X s) := by linarith only [reg.parameter_bounds.1,reg.log_high]
  linarith only [div_le_self (mul_nonneg (by norm_num : (0:ℝ) ≤ 200000) vp) lim,
    vol,s.XY,s.Y2]

end Mother
end BabaiDiameter.LogLog
