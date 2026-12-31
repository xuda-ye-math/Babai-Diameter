import BabaiDiameter.LogLog.ScreenData
import BabaiDiameter.Posterior.Reveal

/-! Conditional moments from testing only the selected differences. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen.Radii
open BabaiDiameter.Testing (Scale)
open Real Matrix Conjugacy Moments
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}
  (T : Radii V s R) {I β : Type*} [Fintype I] {v : G → I → ℂ} {t : ℝ}

/-- The estimate is only needed for pairs whose difference passes the kernel test. -/
structure Good (T : Radii V s R) (v : G → I → ℂ) (t : ℝ) : Prop where
  regular : T.Regular
  floor : exp (-(3*s.W)) ≤ t
  unit : ∀ a ∈ V.sets 1, l2Norm (v a) = 1
  test : ∀ a ∈ V.sets 1, ∀ b ∈ V.sets 1, a⁻¹*b ∈ T.X → ‖ip (v a) (v b)‖ ≤ t+s.ε

theorem diff {a b : G} (ha : a ∈ V.sets 1) (hb : b ∈ V.sets 1) :
    a⁻¹*b ∈ V.sets 2 := V.mono (by norm_num : (1:ℝ)+1 ≤ 2) (V.diff zero_le_one zero_le_one ha hb)

theorem diff_ne {a b : G} (ne : a ≠ b) : a⁻¹*b ≠ 1 := by
  intro e
  exact ne (by simpa [eq_comm] using (inv_mul_eq_iff_eq_mul.mp e))

variable {T}

theorem Good.control (h : T.Good v t) :
    T.data.Control v (s.τ*s.τ) s.diagonal (t+s.ε) :=
  ⟨h.unit,mul_self_nonneg _,T.diagonal,fun _ ha _ hb ne => T.off h.regular (diff ha hb) (diff_ne ne),
    fun a ha b hb ne test => h.test a ha b hb (T.mem.mpr ⟨diff ha hb,diff_ne ne,test⟩)⟩

theorem Good.conditional (h : T.Good v t) {ρ : Law β} {q : β → Law G}
    (sub : ∀ z ∈ ρ.support, (q z).support ⊆ V.sets 1)
    (collision_le : ρ.ex (fun z => collision (q z)) ≤ exp (-(s.h/2))) :
    ρ.ex (fun z => moment (q z) v (4*s.n)) ≤ ((1+s.ζ/2)*t)^(4*s.n) := by
  have e := h.control.average sub (2*s.n)
  rw [show 2*(2*s.n) = 4*s.n by omega] at e
  apply e.trans
  apply le_trans _ (s.cond_bound h.floor)
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left collision_le s.diag_pos.le) _) (by norm_num)

end BabaiDiameter.LogLog.Screen.Radii
