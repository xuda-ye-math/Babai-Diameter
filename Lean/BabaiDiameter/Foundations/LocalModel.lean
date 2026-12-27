import BabaiDiameter.Foundations.Coefficients
import BabaiDiameter.Foundations.Balls

/-! A local model uses an arbitrary total extension. Only values in the domain
are constrained, and every prefix used in a product estimate is checked. -/
set_option autoImplicit false
namespace BabaiDiameter
open Matrix
variable {G : Type*} [Group G] {I : Type*} [Fintype I] [DecidableEq I]

structure LocalModel (Ω : Finset G) (ε : ℝ) (M : G → Matrix I I ℂ) : Prop where
  dimension : Nonempty I
  nonneg : 0 ≤ ε
  one : 1 ∈ Ω
  inv : ∀ x ∈ Ω, x⁻¹ ∈ Ω
  unitary : ∀ x ∈ Ω, M x ∈ unitaryGroup I ℂ
  identity : M 1 = 1
  adjoint : ∀ x ∈ Ω, M x⁻¹ = (M x)ᴴ
  approx : ∀ x ∈ Ω, ∀ y ∈ Ω, x * y ∈ Ω → (M (x*y) - M x * M y).opNorm ≤ ε

namespace LocalModel
variable {Ω C : Finset G} {ε δ : ℝ} {M : G → Matrix I I ℂ}
  (h : LocalModel Ω ε M) {x y : G} {ρ : Matrix I I ℂ}
include h

theorem restrict (sub : C ⊆ Ω) (one : 1 ∈ C) (inv : ∀ x ∈ C, x⁻¹ ∈ C) (le : ε ≤ δ) :
    LocalModel C δ M :=
  ⟨h.dimension, h.nonneg.trans le, one, inv, fun a ha => h.unitary a (sub ha),
    h.identity, fun a ha => h.adjoint a (sub ha), fun a ha b hb hc =>
      (h.approx a (sub ha) b (sub hb) (sub hc)).trans le⟩

theorem norm_le (hx : x ∈ Ω) : (M x).opNorm ≤ 1 :=
  opNorm_le_one_of_unitary (h.unitary _ hx)

theorem coeff_le (hρ : ρ ∈ states I) (hx : x ∈ Ω) : ‖coefficient M ρ x‖ ≤ 1 :=
  (state_trace_bound hρ _).trans (h.norm_le hx)

theorem min_le_one (sub : C ⊆ Ω) : minCoeff M C ≤ 1 := by
  let : Nonempty I := h.dimension
  obtain ⟨ρ,hρ⟩ := states_nonempty (I := I)
  exact (minCoeff_le_max hρ).trans (maxCoeff_le zero_le_one (fun _ hx _ => h.coeff_le hρ (sub hx)))

theorem diff_approx (hx : x ∈ Ω) (hy : y ∈ Ω) (hd : x⁻¹ * y ∈ Ω) :
    ((M x)ᴴ * M y - M (x⁻¹ * y)).opNorm ≤ ε := by
  rw [opNorm_sub_comm, ← h.adjoint _ hx]
  exact h.approx _ (h.inv _ hx) _ hy hd

theorem product_error (w : List G) (letters : ∀ g ∈ w, g ∈ Ω)
    (prefixes : ∀ a : List G, a <+: w → a.prod ∈ Ω) :
    (M w.prod - (w.map M).prod).opNorm ≤ ((w.length - 1 : ℕ) : ℝ) * ε := by
  induction w using List.reverseRecOn with
  | nil => simp [h.identity, opNorm_zero]
  | append_singleton w a ih =>
    by_cases empty : w = []
    · subst w
      simp [opNorm_zero]
    have pos : 0 < w.length := List.length_pos_iff.mpr empty
    have ha : a ∈ Ω := letters a (by simp)
    have hw := prefixes w (List.prefix_append _ _)
    have last : w.prod * a ∈ Ω := by
      simpa using prefixes (w ++ [a]) (by simp)
    have smaller := ih (fun x hx => letters _ (by simp [hx]))
      (fun b hb => prefixes b (hb.trans (List.prefix_append w [a])))
    rw [List.map_append, List.prod_append, List.prod_singleton, List.prod_append,
      List.map_singleton, List.prod_singleton]
    apply (opNorm_sub_le_add_sub _ (M w.prod * M a) _).trans
    rw [← Matrix.sub_mul, opNorm_mul_unitary _ (h.unitary _ ha)]
    refine (add_le_add (h.approx _ hw _ ha last) smaller).trans ?_
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, Nat.cast_sub pos,
      Nat.cast_one]
    exact le_of_eq (by ring)

theorem ball_error (V : BallSystem G) {r : ℝ} (hr : 0 ≤ r)
    (w : List G) (letters : ∀ x ∈ w, x ∈ V.sets r)
    (dom : V.sets (w.length * r) ⊆ Ω) :
    (M w.prod - (w.map M).prod).opNorm ≤ ((w.length - 1 : ℕ) : ℝ) * ε := by
  apply h.product_error
  · intro x hx
    have one : (1:ℝ) ≤ w.length := by
      exact_mod_cast (List.length_pos_of_mem hx : 1 ≤ w.length)
    exact dom (V.mono (le_mul_of_one_le_left hr one) (letters _ hx))
  · intro a ha
    exact dom (V.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha.length_le) hr)
      (V.product hr a (fun x hx => letters x (ha.subset hx))))

end LocalModel
end BabaiDiameter
