import BabaiDiameter.LogLog.Passage
import BabaiDiameter.LogLog.SocleLift

/-! The initial quotient is the original marked group. The factor
threshold is fixed along the chain, including for small later sections. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup Real

def View.original (G : Type*) [Group G] : View G G :=
  ⟨⊤,Subgroup.subtype ⊤,fun x => ⟨⟨x,trivial⟩,rfl⟩⟩

namespace Scales
variable (s : Scales)

def B : ℝ := log 2 * s.W^(5/2:ℝ)

theorem B_eq : s.B = factorLimit s.a.Y := by
  rw [B,factorLimit,s.logY,mul_div_cancel_right₀ _ (by linarith [log_two_gt_d9] : log 2 ≠ 0)]

theorem W_cube : 2*s.W^3 < s.a.X := by
  have w := bits_upper s.a.x_ge
  change s.W ≤ 5 * log (s.a.X:ℝ) at w
  have := s.Wp
  have u : (0:ℝ) < s.a.X := by linarith [s.a.x_ge]
  rw [← log_lt_log_iff (by positivity) u,log_mul (by norm_num) (by positivity),
      log_pow,s.logW]
  norm_num
  nlinarith only [s.ℓpow (n:=2) (by decide),s.ℓ_large,w,log_two_lt_d9]

theorem B_upper : s.B ≤ s.W^3 := by
  calc
    _ ≤ s.W^(5/2:ℝ) := mul_le_of_le_one_left (rpow_nonneg s.Wp.le _) (by linarith [log_two_lt_d9])
    _ ≤ s.W^3 := by
      rw [← rpow_natCast s.W 3]
      exact rpow_le_rpow_of_exponent_le s.W1 (by norm_num)

theorem B_lt : s.B < log (Nat.card s.a.G : ℝ) := by
  have z : (s.a.X:ℝ) < log (Nat.card s.a.G : ℝ) + 1 :=
    Nat.ceil_lt_add_one (Layers.card_log s.a.G)
  linarith only [s.W_cube,s.B_upper,z,one_le_pow₀ (n:=3) s.W1]

theorem deep : Deep s.B (⊤ : Subgroup s.a.G) := simple_deep s.a.na s.B_lt

theorem original_reduced : (View.original s.a.G).Reduced s.B := by
  let H : Subgroup s.a.G := ⊤
  have full : (residual s.B (⊤ : Subgroup H)).map H.subtype = ⊤ :=
    (residual_subtype _ _).trans (deep_iff.mp s.deep)
  have cen : Subgroup.center s.a.G = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
      (fun t => s.a.na (Subgroup.center_eq_top_iff.mp t))
  change H.subtype.ker = Subgroup.centralizer (residual s.B (⊤ : Subgroup H) : Set H)
  rw [ker_subtype]
  refine (bot_unique ?_).symm
  intro x hx
  have m : (x:s.a.G) ∈ Subgroup.center s.a.G := by
    rw [← centralizer_univ,← coe_top,← full]
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact congrArg H.subtype (mem_centralizer_iff.mp hx y hy)
  rw [cen,mem_bot] at m
  exact mem_bot.mpr (Subtype.ext m)

end Scales
end BabaiDiameter.LogLog
