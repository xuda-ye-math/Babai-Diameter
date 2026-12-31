import BabaiDiameter.LogLog.FrozenPairedQuotients

/-! Local multiplicativity along products of elements in a subgroup. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Frozen
open Vtlean.NonVN
open scoped Classical

variable {G F I : Type} [Group G] [Group F] {V : BallSystem G} {H : Subgroup G}
  {D : Finset H} {α : H →* F} {π : H → Equiv.Perm I} {Z : ℕ}

def InWindow (V : BallSystem G) (Z : ℕ) {H : Subgroup G} (x : H) : Prop :=
  x.val ∈ V.sets ((Z:ℝ)^390)

def pair (α : H →* F) (π : H → Equiv.Perm I) (x : H) : F × Equiv.Perm I :=
  (α x,π x)

structure Compatible (V : BallSystem G) (Z : ℕ) (α : H →* F) (π : H → Equiv.Perm I) : Prop where
  mul : ∀ x y, InWindow V Z x → InWindow V Z y → InWindow V Z (x*y) → π (x*y) = π x * π y
  central : ∀ x, InWindow V Z x → α x = 1 → π x = 1

theorem window_one : InWindow V Z (1:H) := V.one (by positivity)

theorem Compatible.one (a : Compatible V Z α π) : π 1 = 1 :=
  a.central _ window_one (map_one _)

theorem Compatible.inv (a : Compatible V Z α π) {x : H} (hx : InWindow V Z x) :
    π x⁻¹ = (π x)⁻¹ := by
  have inv : InWindow V Z x⁻¹ := V.inv hx
  have e := a.mul x⁻¹ x inv hx (by rw [inv_mul_cancel]; exact window_one)
  rw [inv_mul_cancel,a.one] at e
  exact eq_inv_of_mul_eq_one_left e.symm

theorem Compatible.inv_pair (a : Compatible V Z α π) {x : H} (hx : InWindow V Z x) :
    pair α π x⁻¹ = (pair α π x)⁻¹ := Prod.ext (map_inv α x) (a.inv hx)

theorem product_cost {s : ℝ} (pos : 0 ≤ s) (w : List H)
    (short : ∀ x ∈ w, x.val ∈ V.sets s) : w.prod.val ∈ V.sets (s*w.length) := by
  change H.subtype w.prod ∈ _
  rw [map_list_prod,mul_comm]
  apply V.mono (show (w.map H.subtype).length * s ≤ (w.length:ℝ) * s by simp)
  refine V.product pos _ ?_
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact short _ hx

theorem Compatible.product (a : Compatible V Z α π) {s : ℝ} (pos : 0 ≤ s)
    (w : List H) (short : ∀ x ∈ w, x.val ∈ V.sets s) (room : s*w.length ≤ (Z:ℝ)^390) :
    pair α π w.prod = (w.map (pair α π)).prod := by
  induction w with
  | nil =>
    rw [List.prod_nil,List.map_nil,List.prod_nil]
    exact Prod.ext (map_one α) a.one
  | cons x w ih =>
    have within : InWindow V Z (x::w).prod := V.mono room (product_cost pos _ short)
    rw [List.forall_mem_cons] at short
    rw [List.length_cons,Nat.cast_succ,mul_add,mul_one] at room
    have tail : s*w.length ≤ (Z:ℝ)^390 := by linarith only [room,pos]
    have hx : InWindow V Z x := V.mono (by
      linarith only [room,mul_nonneg pos (Nat.cast_nonneg w.length)]) short.1
    have hw : InWindow V Z w.prod := V.mono tail (product_cost pos _ short.2)
    rw [List.prod_cons,List.map_cons,List.prod_cons,← ih short.2 tail]
    exact Prod.ext (map_mul α x w.prod) (a.mul x w.prod hx hw within)

end BabaiDiameter.LogLog.Frozen
