import BabaiDiameter.LogLog.CycloFrequencies
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-! In the highest nonzero product of commuting differences, the quadratic
term of the product law drops out. Thus no logarithm series is needed. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Finset

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {M : G → Module.End ℂ E} {B : E →ₗ[ℂ] ℂ} {x : E} {m k : ℕ}

def Vanishes (M : G → Module.End ℂ E) (B : E →ₗ[ℂ] ℂ) (x : E) (m : ℕ) : Prop :=
  ∀ w : List G, m < w.length → B ((w.map M).prod x) = 0

def ProductLaw (M : G → Module.End ℂ E) : Prop :=
  ∀ g k, M (g*k) = M g + M k + M g * M k

omit [Group G] in
theorem Vanishes.prepend (ann : Vanishes M B x (m+1)) (s : G) :
    Vanishes M (B.comp (M s)) x m := by
  intro w hw
  exact ann (s::w) (by simpa using hw)

omit [Group G] in
theorem Vanishes.prefixPow (ann : Vanishes M B x m) (le : k ≤ m) (s : G) :
    Vanishes M (B.comp ((M s)^(m-k))) x k := by
  intro w hw
  have e := ann (List.replicate (m-k) s ++ w)
    (by rw [List.length_append,List.length_replicate]; omega)
  rwa [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate,
    mul_apply_eq_comp] at e

theorem top_add (law : ProductLaw M) (ann : Vanishes M B x m) (s t : G) :
    B (((M (s*t))^m) x) = B (((M s + M t)^m) x) := by
  induction m generalizing B with
  | zero => rw [pow_zero,pow_zero]
  | succ m ih =>
    have extra := ann (s::t::List.replicate m (s*t)) (by simp)
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.map_replicate,
      List.prod_replicate,mul_apply_eq_comp,mul_apply_eq_comp] at extra
    have a := ih (ann.prepend s)
    have b := ih (ann.prepend t)
    rw [LinearMap.comp_apply,LinearMap.comp_apply] at a b
    rw [pow_succ',pow_succ' (M s + M t)]
    nth_rw 1 [law]
    simp only [mul_apply_eq_comp,LinearMap.add_apply,map_add,extra,a,b,add_zero]

theorem top_step (law : ProductLaw M) (comm : ∀ g k, Commute (M g) (M k))
    (ann : Vanishes M B x m) (n : ℕ) (s : G) :
    step n s (fun t => B ((M t^m) x)) = ∑ k ∈ range m,
      m.choose k • (fun t => (B.comp (M (s^n)^(m-k))) ((M t^k) x)) := by
  ext t
  change B ((M (s^n*t)^m) x) - B ((M t^m) x) = _
  rw [top_add law ann,add_comm,(comm t (s^n)).add_pow,sum_range_succ,Nat.sub_self,
    pow_zero,mul_one,Nat.choose_self,Nat.cast_one,mul_one,LinearMap.add_apply,map_add,
    add_sub_cancel_right,LinearMap.sum_apply,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply,← nsmul_eq_mul',((comm t (s^n)).pow_pow k (m-k)).eq,
    LinearMap.smul_apply,mul_apply_eq_comp,map_nsmul,LinearMap.comp_apply]

end BabaiDiameter.LogLog.Cyclo.Joint
