import BabaiDiameter.LogLog.ScreenVolume
import BabaiDiameter.Testing.Order

/-! Concrete test differences, outer sets and bounds for the normalized kernel. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen.Radii
open BabaiDiameter.Testing (Scale)
open Real Finset Conjugacy
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}
  (T : Radii V s R) {x : G}

theorem r_one : 1 ≤ T.r := T.start.trans T.order
theorem bp : 0 ≤ T.b := zero_le_one.trans T.start
theorem rp : 0 ≤ T.r := zero_le_one.trans T.r_one
include T in
theorem outer : 100 ≤ R := by linarith only [T.room,T.r_one]

noncomputable def data : Data G where
  A := V.sets 1
  B := V.sets T.b
  F := V.sets (T.b+2)
  a := ⟨1,V.one zero_le_one⟩
  b := ⟨1,V.one T.bp⟩
  outer := by
    intro u hu v hv g hg
    exact V.mono (by linarith : 1+(1+T.b) ≤ T.b+2)
      (V.mul zero_le_one (add_nonneg zero_le_one T.bp) hu
        (V.inv (V.mul zero_le_one T.bp hv hg)))

noncomputable def D := V.sets T.r
noncomputable def J := V.sets (T.r+T.b)

theorem d : T.D.Nonempty := ⟨1,V.one T.rp⟩
theorem j : T.J.Nonempty := ⟨1,V.one (add_nonneg T.rp T.bp)⟩
theorem a_card : (T.data.A.card:ℝ) = exp s.h := T.toVolume.base
theorem ν_support : T.data.ν.support = V.sets 1 := support_unifOn _ _
theorem ν_mass : Diffuse T.data.ν (exp (-s.h)) := T.toVolume.unif le_rfl _
theorem inside {g v : G} (hg : g ∈ T.data.B) (hv : v ∈ T.D) :
    g⁻¹*v ∈ T.J := V.mono (le_of_eq (add_comm _ _)) (V.diff T.bp T.rp hg hv)
theorem translated {g k : G} (hg : g ∈ T.data.A) (hk : k ∈ T.J) :
    g*k ∈ V.sets (3*T.r) :=
  V.mono (by linarith only [T.r_one,T.order] : 1+(T.r+T.b) ≤ 3*T.r)
    (V.mul zero_le_one (add_nonneg T.rp T.bp) hg hk)

theorem ratio : T.data.M ≤ s.τ :=
  (div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr T.data.b))).mpr T.first

theorem diagonal : T.data.N 1 ≤ s.diagonal := by
  rw [Data.N_diag,T.a_card,div_le_iff₀ (exp_pos _),Scale.diagonal,← exp_add,add_comm]
  exact T.toVolume.card (by linarith only [T.room,T.order,T.r_one] : T.b+2 ≤ R)

noncomputable def X : Finset G := by
  classical
  exact (V.sets 2).filter fun y => y ≠ 1 ∧ 1/2 ≤ T.data.N y

theorem mem : x ∈ T.X ↔ x ∈ V.sets 2 ∧ x ≠ 1 ∧ 1/2 ≤ T.data.N x := by
  classical
  exact mem_filter

theorem subset : T.X ⊆ V.sets 2 := fun _ hx => (T.mem.mp hx).1

def Regular (T : Radii V s R) : Prop := ∀ x ∈ T.X, Central T.data.B x s.τ

theorem off (ok : T.Regular) (hx : x ∈ V.sets 2) (ne : x ≠ 1) :
    T.data.N x ≤ s.τ*s.τ := by
  by_cases high : 1/2 ≤ T.data.N x
  · exact (T.data.N_le (ok x (T.mem.mpr ⟨hx,ne,high⟩))).trans
      (mul_le_mul_of_nonneg_right T.ratio s.τ_pos.le)
  exact (lt_of_not_ge high).le.trans ((by norm_num : (1:ℝ)/2 ≤ 1).trans
    (one_le_mul_of_one_le_of_one_le s.τ_one s.τ_one))

end BabaiDiameter.LogLog.Screen.Radii
