import BabaiDiameter.LogLog.ShiftSpaceData
import BabaiDiameter.LogLog.ShiftSpaceMinor

/-! A dissociated set of translates bounds the size of every invertible minor in the block. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.ShiftSpace
open Matrix Finset
variable {M I : Type} [AddCommGroup M] [Finite M] [DecidableEq I]

structure Block (d : Input M I) (n : ℕ) where
  row : Fin n → d.Row
  col : Fin n → d.Col
  rows : ∀ i, len (row i).2 ≤ d.radius n
  cols : ∀ j, len (col j).2 ≤ d.radius n
  det : (square d.entry row col).det ≠ 0

namespace Block
variable {d : Input M I} {n : ℕ} (B : Block d n)

noncomputable def mat := square d.entry B.row B.col

noncomputable def raw (x : d.Row) : Fin n → ℚ := fun j => d.entry x (B.col j)
noncomputable def value (c : d.Col) : Fin n → ℚ := fun i => d.entry (B.row i) c
noncomputable def coords (x : d.Row) := B.raw x ᵥ* B.mat⁻¹

def Stable : Prop :=
  ∀ x c, len x.2 ≤ d.radius (n + 1) → len c.2 ≤ d.radius (n + 1) →
    B.coords x ⬝ᵥ B.value c = d.entry x c

theorem unit_det : IsUnit B.mat.det := isUnit_iff_ne_zero.mpr B.det

include B in
theorem dimension (hn : n ≤ 2 * d.Z + 1) : n ≤ 2 * d.Z := by
  classical
  let m (i : Fin n) := d.point (B.row i)
  let r (x : M) : Fin n → ℚ := fun j => d.read x (B.col j)
  obtain ⟨S, sub, card, span⟩ := dissociated_span d.size (Set.range m)
  have ct : S.card ≤ 2 * d.Z := by exact_mod_cast card
  have short : (S.card : ℝ) * d.ρ < 1 / 2 :=
    (mul_le_mul_of_nonneg_right card d.pos.le).trans_lt d.total_small
  have bound (j : Fin n) (x : M) (hx : x ∈ Set.range m) :
      ‖(B.col j).1.val (d.a (B.col j).2 x)‖ ≤ d.ρ := by
    obtain ⟨i, rfl⟩ := hx
    rw [← lift_abs]
    apply d.entry_small (B.row i) (B.col j)
    have := d.fits hn
    have := B.rows i
    have := B.cols j
    omega
  have top : Submodule.span ℚ (S.image r : Set (Fin n → ℚ)) = ⊤ := by
    apply full_span B.det
    intro i
    have hm : m i ∈ Set.range m := ⟨i, rfl⟩
    obtain ⟨c, hc, eq⟩ := span _ hm
    have row : square d.entry B.row B.col i = ∑ s ∈ S, (c s : ℚ) • r s := by
      funext j
      rw [Finset.sum_apply]
      simp_rw [Pi.smul_apply, Int.cast_smul_eq_zsmul]
      have e : ∑ s ∈ S, c s • d.a (B.col j).2 s = d.a (B.col j).2 (m i) := by
        rw [← eq, map_sum]
        exact sum_congr rfl fun _ _ => (map_zsmul _ _ _).symm
      exact (lift_sum (B.col j).1.val _ S (d.a (B.col j).2) c short d.tiny (bound j _ hm)
        (fun s hs => bound j _ (sub hs)) hc e).symm
    rw [row]
    exact Submodule.sum_mem _ fun s hs =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem r hs))
  have le : Module.finrank ℚ (Submodule.span ℚ (S.image r : Set (Fin n → ℚ))) ≤ S.card :=
    (finrank_span_finset_le_card (R := ℚ) (S.image r)).trans card_image_le
  rw [top, finrank_top, Module.finrank_pi, Fintype.card_fin] at le
  exact le.trans ct

end Block
end BabaiDiameter.LogLog.ShiftSpace
