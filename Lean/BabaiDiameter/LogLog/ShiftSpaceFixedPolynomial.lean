import BabaiDiameter.LogLog.ShiftSpaceFixedRelations
import BabaiDiameter.LogLog.CycloShortProjection

/-! Polynomial consequences of the short relations, and complex matrix coefficients. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed
open ShiftSpace Matrix Polynomial Finset
variable {M I : Type} [AddCommGroup M] [DecidableEq I] {d : Data M I} {k : ℕ}

theorem complex_injective : Function.Injective (Cyclo.complexify k) :=
  Matrix.toLin'.injective.comp (Matrix.map_injective (Rat.cast_injective (α := ℂ)))

theorem complex_eval (A : Mat k) (P : ℤ[X]) :
    Cyclo.complexify k (aeval A P) = aeval (Cyclo.complexify k A) P := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul, map_pow]

namespace Model
variable (C : Model d k)

theorem poly_eval (b : FreeGroup I) (P : ℤ[X]) :
    aeval (C.T b) P = ∑ j ∈ range (P.natDegree + 1), P.coeff j • C.T (b ^ j) := by
  rw [aeval_eq_sum_range]
  exact sum_congr rfl fun j _ => by rw [map_pow]

theorem poly_comm (b : FreeGroup I) (P : ℤ[X]) (u : FreeGroup I) :
    Commute (C.T u) (aeval (C.T b) P) := by
  rw [C.poly_eval]
  exact Commute.sum_right _ _ _ fun _ _ => (C.comm _ _).smul_right _

theorem relation (b : FreeGroup I) (hb : len b ≤ d.Z ^ 5) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree ≤ d.D ∧ aeval (C.T b) P = 0 := by
  obtain ⟨P, monic, deg, coeff, zero⟩ := d.rel b hb
  refine ⟨P, monic, deg, ?_⟩
  rw [C.poly_eval]
  apply C.zero_sum _ _ _ _ _ zero
  · intro j hj
    have le : j ≤ d.Z := (Nat.le_of_lt_succ (mem_range.mp hj)).trans (deg.trans d.dle)
    apply ((Cyclo.length_power b j).trans (Nat.mul_le_mul le hb)).trans
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right d.zp (by decide : 6 ≤ 77)).trans (Nat.le_mul_of_pos_left _ (by decide))
  · have h := sum_le_card_nsmul (range (P.natDegree + 1)) (fun j => ‖P.coeff j‖) 1
      (fun j _ => by rw [Int.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast coeff j)
    rw [nsmul_eq_mul, mul_one, card_range] at h
    have low := d.dle
    have high := d.large
    have card : ((P.natDegree + 1 : ℕ) : ℝ) ≤ 2 * (d.Z : ℝ) :=
      by exact_mod_cast (show P.natDegree + 1 ≤ 2 * d.Z by omega)
    exact (mul_le_mul_of_nonneg_right (h.trans card) d.pos.le).trans_lt
      (d.toInput.total_small.trans (by norm_num))

theorem poly_read {b : FreeGroup I} (hb : len b ≤ d.D ^ 10)
    {P : ℤ[X]} (hp : P.natDegree ≤ 10 * d.D ^ 6) :
    C.Read (d.Z ^ 77) (aeval (C.T b) P)
      (∑ j ∈ range (P.natDegree + 1), P.coeff j • d.a (b ^ j)) := by
  rw [C.poly_eval]
  apply C.read_sum
  intro j hj
  have le := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hp
  exact (Cyclo.length_power b j).trans ((Nat.mul_le_mul le hb).trans d.projection_size)

noncomputable def row (x : d.X₀) (u : FreeGroup I) : Vec k →ₗ[ℂ] ℂ :=
  dotProductBilin ℂ ℂ ((algebraMap ℚ ℂ) ∘ (C.v x ᵥ* C.T u))

noncomputable def col (χ : d.P) (w : FreeGroup I) : Vec k :=
  (algebraMap ℚ ℂ) ∘ (C.T w *ᵥ C.e χ)

theorem probe_norm (x : d.X₀) (χ : d.P) (u w : FreeGroup I) (A : Mat k) :
    ‖C.row x u ((Cyclo.complexify k A) (C.col χ w))‖ = |C.probe x χ u w A| := by
  let f := algebraMap ℚ ℂ
  let v := C.v x ᵥ* C.T u
  let y := C.T w *ᵥ C.e χ
  have eq : f (v ⬝ᵥ A *ᵥ y) = C.row x u ((Cyclo.complexify k A) (C.col χ w)) := by
    rw [RingHom.map_dotProduct]
    have t : f ∘ (A *ᵥ y) = A.map f *ᵥ (f ∘ y) := funext (f.map_mulVec A y)
    rw [t]
    rfl
  rw [← eq]
  exact Complex.norm_ratCast _

theorem transfer {b : FreeGroup I} (hb : len b ≤ d.D ^ 10) {J : Mat k} {δ : ℝ}
    (peak : ∀ (v : Vec k →ₗ[ℂ] ℂ) (x : Vec k),
      (∀ i : ℕ, i ≤ d.Z ^ 6 → ‖v (((complexShift C.T b) ^ i) x)‖ ≤ d.ρ) →
        ‖v ((Cyclo.complexify k J) x)‖ ≤ δ) : C.Bound (d.Z ^ 77) J δ := by
  intro x χ u w hu hw
  rw [← C.probe_norm]
  apply peak
  intro i hi
  have le : len (b ^ i) ≤ 2 * d.Z ^ 77 := by
    apply ((Cyclo.length_power b i).trans
      (Nat.mul_le_mul hi (hb.trans (d.slow_pow (by decide))))).trans
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right d.zp (by decide : 7 ≤ 77)).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [← map_pow]
  exact (C.probe_norm x χ u w (C.T (b ^ i))).le.trans ((C.word _ le).2 x χ u w hu hw)

end Model
end BabaiDiameter.LogLog.Fixed
