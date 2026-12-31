import BabaiDiameter.LogLog.WindowLocal
import BabaiDiameter.LogLog.Chains

/-! All bounds at the original scale use a fixed exponent. The
hypothetical counterexamples permit this choice before starting. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Matrix Vtlean.NonVN Subgroup
open scoped Classical
namespace Mother
variable (s : Scales)

def exponent : ℕ := 10^140
def k : ℝ := exponent
def X := (s.P:ℝ)^4
def Q := radiusScale k (X s)
def T := (s.P:ℝ)^(10^107:ℕ)
def Ω := s.original.sets (T s)
def Z := s.P^20000
set_option maxRecDepth 5000

theorem large_floor (large : 10^600 ≤ s.q) : 10^200 ≤ s.q :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 200 ≤ 600)).trans large

theorem k_eq : k = 10^140 := by rw [k,exponent,Nat.cast_pow,Nat.cast_ofNat]

theorem tiny : selectionError k ≤ 1/10^20 := by
  rw [selectionError,k_eq,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_sqrt_of_sq_le
  norm_num

theorem Q_eq : Q s = (s.P:ℝ)^(4*exponent) := by
  rw [Q,radiusScale,k,X,exp_nat_mul,exp_log (pow_pos s.Pp _),← pow_mul]

theorem Q_one : 1 ≤ Q s := (Q_eq s).symm ▸ one_le_pow₀ s.P1

theorem T_one : 1 ≤ T s := one_le_pow₀ s.P1

theorem Z_pos : 0 < (Z s:ℝ) := Nat.cast_pos.mpr (pow_pos (Nat.cast_pos.mp s.Pp) 20000)

theorem cost : 1000*(s.a.X:ℝ)^2 ≤ X s := by
  rw [X,show 4=2+2 from rfl,pow_add]
  have a := le_self_pow₀ s.P1 (by decide : 2 ≠ 0)
  exact mul_le_mul (by linarith only [s.P_large,a])
    (pow_le_pow_left₀ (by positivity) s.X_bound _) (sq_nonneg _) (sq_nonneg _)

theorem access (large : 10^600 ≤ s.q) : Regime k (X s) := by
  refine ⟨by rw [k_eq]; norm_num,?_,one_le_pow₀ s.P1⟩
  rw [k_eq,X,log_pow,Nat.cast_ofNat]
  linarith only [large_floor s large,s.q_le,s.ℓ_le,s.W_le_logP]

theorem escape (large : 10^600 ≤ s.q) : ¬ ∀ g, g ∈ ball (Ω s) ((Q s)^3000) := by
  intro h
  have len : (Q s)^3000 * T s = (s.P:ℝ)^((4*exponent)*3000+10^107) := by
    rw [Q_eq,T,← pow_mul,← pow_add]
  apply s.ball_gap (c:=(4*exponent)*3000+10^107)
  · apply le_trans _ ((large_floor s large).trans (le_self_pow₀ s.q1 (by decide)))
    norm_num [exponent]
  intro x
  rw [← len]
  exact s.original.words (zero_le_one.trans (T_one s)) (pow_nonneg (zero_le_one.trans
    (Q_one s)) 3000) (Finset.Subset.refl _) (h x)

theorem good : Admissible (Ω s) := by
  have sub : s.a.A ⊆ Ω s := subset_ball (T_one s)
  exact ⟨sub s.a.good.unit,fun _ hx => mem_ball_inv hx,top_unique
    (s.a.good.generates.ge.trans (closure_mono sub))⟩

theorem normal (x : s.a.G) (ne : x ≠ 1) : normalClosure ({x} : Set s.a.G) = ⊤ :=
  (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_left (fun b =>
    ne (mem_bot.mp (b.le (subset_normalClosure (Set.mem_singleton x)))))

theorem size (F : Finset s.a.G) (ne : F.Nonempty) : log (F.card:ℝ) ≤ s.a.X := by
  have p : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ne)
  apply (log_le_log p (Nat.cast_le.mpr (Finset.card_le_univ _))).trans
  rw [← Nat.card_eq_fintype_card]
  exact s.a.card_le

end Mother
end BabaiDiameter.LogLog
