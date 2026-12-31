import BabaiDiameter.LogLog.ScreenData
import BabaiDiameter.Conjugacy.Shift

/-! A common translate with a large fraction of conjugate differences. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Screen.Radii
open BabaiDiameter.Testing (Scale)
open Real Finset Conjugacy
variable {G : Type*} [Group G] {V : BallSystem G} {s : Scale} {R : ℝ}
  (T : Radii V s R) {x : G}

theorem pick (ok : T.Regular) (hx : x ∈ T.X) {E : Finset G} (sub : E ⊆ T.D)
    (many : s.ζ*exp (-(2*s.W))*T.D.card ≤ E.card) :
    ∃ k ∈ T.J, exp (-(s.ζ*s.n)) ≤
      (T.data.ν.prod T.data.ν).pr (fun a => Hit E x ((a.1*k)⁻¹*(a.2*k))) := by
  obtain ⟨_,_,test⟩ := T.mem.mp hx
  obtain ⟨k,hk,prob⟩ := T.data.pick (ok _ hx) test
    (fun _ hg _ hv => T.inside hg (sub hv)) T.j
  let p := (T.data.ν.prod T.data.ν).pr (fun a => Hit E x ((a.1*k)⁻¹*(a.2*k)))
  have nn : 0 ≤ p := Law.pr_nonneg _ _
  have tp := s.τ_pos
  have dp : 0 < (T.D.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr T.d)
  have a : 2*T.data.M*T.J.card ≤ 2*s.τ*(s.τ*T.D.card) :=
    mul_le_mul (mul_le_mul_of_nonneg_left T.ratio (by norm_num)) T.second
      (Nat.cast_nonneg _) (by positivity)
  have b : (s.ζ*exp (-(2*s.W)))*T.D.card ≤ 2*s.τ*(s.τ*T.D.card)*s.τ*p :=
    (many.trans prob).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a tp.le) nn)
  refine ⟨k,hk,le_of_mul_le_mul_left ?_ (show 0 < 2*s.τ*s.τ*s.τ*T.D.card by positivity)⟩
  change _ ≤ _ * p
  linarith only [b,mul_le_mul_of_nonneg_right s.shift_loss dp.le]

end BabaiDiameter.LogLog.Screen.Radii
