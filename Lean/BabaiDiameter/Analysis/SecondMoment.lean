import BabaiDiameter.Foundations.LocalModel
import BabaiDiameter.Analysis.Gram

/-! The second-moment inequality with the minimizing state, including its
two different numerical uses in the diameter argument. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix Real
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]
  {M : G → Matrix I I ℂ} {A C Ω : Finset G} {ε : ℝ}

/-- C may be any set in the domain containing the differences of A. -/
theorem LocalModel.second_moment (h : LocalModel Ω ε M) (ha : A.Nonempty)
    (sub : A ⊆ Ω) (dom : C ⊆ Ω) (diff : ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ C) :
    1 / (Fintype.card I : ℝ)^2 ≤ 1 / (A.card : ℝ) + (minCoeff M C + ε)^2 := by
  let : Nonempty I := h.dimension
  let : Nonempty (↥A) := ha.to_subtype
  obtain ⟨ρ, hρ, eq, _⟩ := minCoeff_attained M C
  have coeff (i j : ↥A) (ne : i ≠ j) : ‖(ρ * M (i.val⁻¹ * j.val)).trace‖ ≤ minCoeff M C := by
    exact (le_maxCoeff (diff _ i.property _ j.property)
      (fun one => ne (Subtype.ext (inv_mul_eq_one.mp one)))).trans_eq eq
  have bound := local_gram_floor (fun x : ↥A => M x.val) (fun x y => M (x.val⁻¹ * y.val))
    (fun x => mem_unitaryGroup_iff'.mp (h.unitary _ (sub x.property))) ρ hρ.1 hρ.2 coeff
    (fun x y _ => h.diff_approx (sub x.property) (sub y.property)
      (dom (diff _ x.property _ y.property)))
  rwa [Fintype.card_coe] at bound

theorem LocalModel.ball_moment (h : LocalModel Ω ε M) (V : BallSystem G)
    {r t : ℝ} (hr : 0 ≤ r) (fit : r+r ≤ t) (dom : V.sets t ⊆ Ω) :
    1 / (Fintype.card I : ℝ)^2 ≤ 1 / ((V.sets r).card : ℝ) + (minCoeff M (V.sets t) + ε)^2 :=
  h.second_moment ⟨1,V.one hr⟩ ((V.mono (by linarith : r ≤ t)).trans dom) dom
    (fun _ hx _ hy => V.mono fit (V.diff hr hr hx hy))

theorem moment_degree {d n t Y : ℝ} (dp : 0 < d) (yp : 0 < Y) (many : Y^2 ≤ n)
    (tn : 0 ≤ t + ε) (tc : t ≤ 1 / Y) (ec : ε ≤ 1 / Y)
    (moment : 1 / d^2 ≤ 1 / n + (t + ε)^2) : Y ≤ 3*d := by
  have b : 1 / d^2 ≤ 1 / Y^2 + (1 / Y + 1 / Y)^2 :=
    moment.trans (add_le_add (one_div_le_one_div_of_le (by positivity) many)
      (pow_le_pow_left₀ tn (add_le_add tc ec) _))
  field_simp at b
  nlinarith [sq_nonneg (Y - 3*d)]

theorem moment_coefficient {d n t : ℝ} (dp : 0 < d) (many : 16*d^2 ≤ n)
    (tn : 0 ≤ t + ε) (ec : ε ≤ 1 / (4*d))
    (moment : 1 / d^2 ≤ 1 / n + (t + ε)^2) : 1 / (2*d) < t := by
  by_contra! rev
  have b : 1 / d^2 ≤ 1 / (16*d^2) + (1 / (2*d) + 1 / (4*d))^2 :=
    moment.trans (add_le_add (one_div_le_one_div_of_le (by positivity) many)
      (pow_le_pow_left₀ tn (add_le_add rev ec) _))
  field_simp at b
  norm_num at b

end BabaiDiameter
