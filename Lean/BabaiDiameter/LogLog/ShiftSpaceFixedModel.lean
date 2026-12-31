import BabaiDiameter.LogLog.ShiftSpaceFixedData

/-! Evaluation between spanning rows and columns of the rational shift model. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Fixed
open ShiftSpace Matrix Real
variable {M I : Type} [AddCommGroup M] [DecidableEq I]

structure Model (d : Data M I) (k : ℕ) where
  r : ℕ
  T : FreeGroup I →* Mat k
  v : d.X₀ → Fin k → ℚ
  e : d.P → Fin k → ℚ
  dim : k ≤ 2 * d.Z
  comm : ∀ u w, Commute (T u) (T w)
  bound : ∀ u : FreeGroup I, len u ≤ d.Z ^ 77 → ∀ i j,
    |(T u i j : ℝ)| ≤ exp (20 * (d.Z : ℝ) ^ 2)
  rows : Submodule.span ℚ {y | ∃ x u, len u ≤ r ∧ y = v x ᵥ* T u} = ⊤
  cols : Submodule.span ℚ {y | ∃ χ u, len u ≤ r ∧ y = T u *ᵥ e χ} = ⊤
  pair : ∀ x : d.X₀, ∀ χ : d.P, ∀ u w, len u ≤ r + 4 * d.Z ^ 77 →
    len w ≤ r + 4 * d.Z ^ 77 →
    let b := ((v x ⬝ᵥ (T u * T w) *ᵥ e χ : ℚ) : ℝ)
    |b| ≤ d.ρ ∧ (b : Torus) = χ.val (d.a (u * w) x.val)

theorem exists_model [Finite M] [Finite I] (d : Data M I) : ∃ k, Nonempty (Model d k) := by
  obtain ⟨k, r, T, v, e, dim, _, _, comm, bound, rows, cols, pair⟩ :=
    shift_space d.P d.X₀ d.a d.act d.one d.comm d.size d.large d.pos d.bound d.gen d.sep d.small
  exact ⟨k, ⟨⟨r, T, v, e, dim, comm, bound, rows, cols, pair⟩⟩⟩

noncomputable def tor : ℝ →+ Torus :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

theorem tor_small {x : ℝ} (hx : |x| < 1 / 2) : ‖tor x‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one]; exact hx.le)

theorem tor_zero {x : ℝ} (hx : |x| < 1) (hz : tor x = 0) : x = 0 := by
  obtain ⟨n, eq⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  rw [zsmul_eq_mul, mul_one] at eq
  by_contra ne
  have nz : n ≠ 0 := fun h => ne (by rw [← eq, h, Int.cast_zero])
  rw [← eq] at hx
  exact hx.not_ge (by exact_mod_cast Int.one_le_abs nz)

namespace Model
variable {d : Data M I} {k : ℕ} (C : Model d k)

noncomputable def probe (x : d.X₀) (χ : d.P) (u w : FreeGroup I) : Mat k →+ ℝ where
  toFun A := ((C.v x ᵥ* C.T u) ⬝ᵥ A *ᵥ (C.T w *ᵥ C.e χ) : ℚ)
  map_zero' := by rw [zero_mulVec, dotProduct_zero, Rat.cast_zero]
  map_add' A B := by rw [add_mulVec, dotProduct_add, Rat.cast_add]

theorem probe_mul (x : d.X₀) (χ : d.P) (u w t : FreeGroup I) (A : Mat k) :
    C.probe x χ u w (C.T t * A) = C.probe x χ (u * t) w A := by
  simp only [probe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul,
    dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

theorem probe_one (x : d.X₀) (χ : d.P) (u w : FreeGroup I) :
    C.probe x χ u w 1 = ((C.v x ⬝ᵥ (C.T u * C.T w) *ᵥ C.e χ : ℚ) : ℝ) := by
  simp only [probe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, vecMul_one,
    ← mulVec_mulVec, dotProduct_mulVec]

theorem probe_separates {A : Mat k}
    (z : ∀ x χ u w, len u ≤ C.r → len w ≤ C.r → C.probe x χ u w A = 0) :
    A = 0 := by
  have kill : ⊤ ≤ A.mulVecLin.ker := by
    rw [← C.cols, Submodule.span_le]
    rintro _ ⟨χ, w, hw, rfl⟩
    apply LinearMap.mem_ker.mpr
    let c := A *ᵥ (C.T w *ᵥ C.e χ)
    have h : ⊤ ≤ (dotProductEquiv ℚ (Fin k) c).ker := by
      rw [← C.rows, Submodule.span_le]
      rintro _ ⟨x, u, hu, rfl⟩
      apply LinearMap.mem_ker.mpr
      change c ⬝ᵥ C.v x ᵥ* C.T u = 0
      rw [dotProduct_comm]
      exact Rat.cast_eq_zero.mp (z x χ u w hu hw)
    exact dotProduct_eq_zero c fun v => LinearMap.mem_ker.mp (h (show v ∈ (⊤ : Submodule ℚ (Fin k → ℚ)) from Submodule.mem_top))
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  exact LinearMap.mem_ker.mp (kill (show v ∈ (⊤ : Submodule ℚ (Fin k → ℚ)) from Submodule.mem_top))

end Model
end BabaiDiameter.LogLog.Fixed
