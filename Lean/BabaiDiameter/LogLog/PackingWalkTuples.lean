import BabaiDiameter.LogLog.PackingWalkMix

/-! Two-point tests of conjugates are sums of four-point tests of the original walk. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Vtlean.NonVN Finset Real
open scoped Classical commutatorElement

variable {G Y : Type} [Group G] [Fintype Y] [MulAction G Y]

def twist (s g : G) := g*s*g⁻¹

private theorem split_twist (μ : Law G) (s : G) (a b : Y) (E : Y → Y → Prop) :
    μ.pr (fun g => E (twist s g • a) (twist s g • b)) =
      ∑ c : Y × Y, μ.pr fun g => g • c.1 = a ∧ g • c.2 = b ∧
        E (g • s • c.1) (g • s • c.2) := by
  rw [Law.pr_eq_sum_fiber _ _ (fun g => (g⁻¹ • a,g⁻¹ • b))]
  refine sum_congr rfl ?_
  rintro ⟨c,d⟩ _
  apply Law.pr_congr
  intro g
  simp only [Prod.mk.injEq,twist,mul_smul]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,h⟩
    exact ⟨smul_inv_smul _ _,smul_inv_smul _ _,h⟩
  · rintro ⟨rfl,rfl,h⟩
    simpa only [inv_smul_smul,true_and] using h

variable [Finite G] {B : ℝ} {μ : Law G}

namespace Mixing
variable (mix : Mixing B μ) (bp : 1000 ≤ B) (size : (Fintype.card Y:ℝ) ≤ B^3)
include mix bp size

theorem point (a : Y) (E : Y → Prop) :
    μ.pr (fun g => E (g • a)) ≤ (unif G).pr (fun g => E (g • a)) + 1/1000 := by
  have b1 : 1 ≤ B := by linarith only [bp]
  apply (mix (size.trans (pow_le_pow_right₀ b1 (by decide : 3 ≤ 12))) a E).trans
  gcongr
  exact bp.trans (le_self_pow₀ b1 (by decide))

theorem conjugate_pair (s : G) (a b : Y) (E : Y → Y → Prop) :
    μ.pr (fun g => E (twist s g • a) (twist s g • b)) ≤
      (unif G).pr (fun g => E (twist s g • a) (twist s g • b)) + 1/1000 := by
  have b1 : 1 ≤ B := by linarith only [bp]
  have b0 := zero_lt_one.trans_le b1
  have card : (Fintype.card (Y × Y × Y × Y):ℝ) ≤ B^12 := by
    simp only [Fintype.card_prod,Nat.cast_mul]
    calc
      _ ≤ B^3*(B^3*(B^3*B^3)) := by gcongr
      _ = _ := by ring
  let event (c : Y × Y) (g : G) := g • c.1 = a ∧ g • c.2 = b ∧
    E (g • s • c.1) (g • s • c.2)
  have test (c : Y × Y) :
      μ.pr (event c) ≤ (unif G).pr (event c)+1/B^20 :=
    mix card (c.1,c.2,s • c.1,s • c.2)
      (fun z => z.1 = a ∧ z.2.1 = b ∧ E z.2.2.1 z.2.2.2)
  rw [split_twist,split_twist]
  refine (sum_le_sum (s := univ) (fun c _ => test c)).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ B^3*B^3*(1/B^20) := by gcongr
    _ ≤ 1/1000 := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
      calc
        _ ≤ B^3*B^3*B := mul_le_mul_of_nonneg_left bp (by positivity)
        _ = B^7 := by ring
        _ ≤ B^20 := pow_le_pow_right₀ b1 (by decide)

theorem conjugate_point (s : G) (a b : Y) :
    μ.pr (fun g => twist s g • a = b) ≤
      (unif G).pr (fun g => twist s g • a = b) + 1/1000 :=
  mix.conjugate_pair bp size s a a (fun x _ => x = b)

end Mixing

end BabaiDiameter.LogLog.Packing
