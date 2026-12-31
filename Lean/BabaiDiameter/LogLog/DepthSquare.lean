import BabaiDiameter.LogLog.DepthSquareAverage

/-! Pointwise control by the averaged commutator cost. Split a fixed
element of the subgroup as the product of two uniform elements. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Depth
open Real Matrix Quantum
open scoped commutatorElement

namespace Square
variable {G : Type} [Group G] (a : Meter G)

private theorem product (x y : G) : a.cost (x*y) ≤ 2*(a.cost x + a.cost y) := by
  let X := (a.U.rep x-1) * a.B
  let Y := a.U.rep x * ((a.U.rep y-1) * a.B)
  have eq : (a.U.rep (x*y)-1)*a.B = X+Y := by
    unfold X Y
    rw [map_mul]
    noncomm_ring
  have sq : (X+Y).frobeniusNorm^2 ≤
      2*(X.frobeniusNorm^2+Y.frobeniusNorm^2) := by
    apply (pow_le_pow_left₀ (frobeniusNorm_nonneg _) (frobeniusNorm_add_le X Y) 2).trans
    nlinarith only [sq_nonneg (X.frobeniusNorm - Y.frobeniusNorm)]
  unfold Y at sq
  rw [unit_left (a.U.unitary x)] at sq
  rw [Meter.cost,eq]
  exact sq

private theorem invariant (t x : G) : a.cost (t*x*t⁻¹) = a.cost x := by
  have eq : a.U.rep (t*x*t⁻¹) - 1 = a.U.rep t * (a.U.rep x-1) * a.U.rep t⁻¹ := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,← map_mul,← map_mul,← map_mul,
      mul_inv_cancel,map_one]
  rw [Meter.cost,eq,Matrix.mul_assoc _ (a.U.rep t⁻¹),← a.fixed,
    ← Matrix.mul_assoc,unit_right (a.U.unitary t⁻¹),
    Matrix.mul_assoc,unit_left (a.U.unitary t)]
  rfl

theorem average (L : Subgroup G) [Fintype L] (x : G) (z : L) :
    a.cost ⁅x,z.val⁆ ≤ 4*((Fintype.card L:ℝ)⁻¹ * ∑ t : L, a.cost ⁅x,t.val⁆) := by
  let e := (Equiv.inv L).trans (Equiv.mulRight z)
  let f (t : L) := a.cost ⁅x,t.val⁆
  have point (t : L) : f z ≤ 2*(f t + f (e t)) := by
    have id : ⁅x,z.val⁆ = ⁅x,t.val⁆ * (t.val * ⁅x,(e t).val⁆ * t.val⁻¹) := by
      rw [show (e t).val = t.val⁻¹*z.val from rfl]
      simp only [commutatorElement_def]
      group
    unfold f
    rw [id]
    exact (product a _ _).trans_eq (by rw [invariant])
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun t _ => point t)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_add_distrib,e.sum_comp f] at sum
  have p : 0 < (Fintype.card L:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ (Fintype.card L:ℝ)⁻¹ * (4*∑ t, f t) :=
      (le_inv_mul_iff₀ p).mpr (sum.trans_eq (by ring))
    _ = 4*((Fintype.card L:ℝ)⁻¹ * ∑ t, f t) := by ring

end Square

theorem Meter.square {G : Type} [Group G] [Finite G] (a : Meter G)
    (L : Subgroup G) (normal : L.Normal) :
    ∃ b : Meter G, b.dim = a.dim^2 ∧
      (∀ x, (∀ z ∈ L, a.cost ⁅x,z⁆ = 0) → b.cost x = 0) ∧
      ∀ x, ∀ z ∈ L, a.cost ⁅x,z⁆ ≤ 4*b.cost x := by
  let _ := Fintype.ofFinite L
  obtain ⟨b,dim,eq⟩ := Square.build a L
  refine ⟨b,dim,?_,?_⟩
  · intro x h
    rw [eq,Finset.sum_eq_zero (fun z _ => h z.val z.property),mul_zero]
  intro x z hz
  rw [eq]
  exact Square.average a L x ⟨z,hz⟩

end BabaiDiameter.LogLog.Depth
