import BabaiDiameter.LogLog.DepthCompareColumns
import BabaiDiameter.LogLog.DepthCompareLast

/-! Returning from a short soluble permutation image to the original subgroup. -/
set_option autoImplicit false

namespace BabaiDiameter.LogLog.Depth
open Subgroup Vtlean.NonVN Blocks Phases Real
open scoped commutatorElement

namespace Comparison

variable {G I J : Type} [Group G] [Fintype I] [DecidableEq I] [DecidableEq J]
  {s : Scales} {V : BallSystem G} {M : G → Matrix I I ℂ}
  {D : Subgroup G} {e : I → J} {σ : G → Equiv.Perm J} {χ : J → G → ℂˣ}
  {T R : Set G}

variable [Finite G] [Fintype J]

theorem fixed_generators (h : Columns.Setting V 1 s.P D M e σ χ)
    (size : log (Nat.card G) ≤ (s.P:ℝ)) (Z : Set G) (sub : Z ⊆ (V.sets 1:Set G))
    (H : Subgroup (Equiv.Perm J)) (le : σ '' Z ⊆ (H:Set _))
    {j : ℕ} (jc : (4:ℝ)^j ≤ s.P) (done : Layers.term H j = ⊥) :
    ∃ A : Finset G, A.Nonempty ∧ closure (A:Set G) = Layers.term (closure Z) j ∧
      ∀ x ∈ A, Fixed V 1 s.P σ 10 x := by
  let S := (Set.toFinite Z).toFinset
  have coe : (S:Set G) = Z := Set.Finite.coe_toFinset _
  have short : S ⊆ V.sets 1 := Finset.coe_subset.mp (by rw [coe]; exact sub)
  have trivial : Layers.term (closure (σ '' (S:Set G))) j = ⊥ := by
    rw [coe]
    exact bot_unique ((Layers.mono ((closure_le H).mpr le) j).trans done.le)
  have : Nonempty J := h.model.dimension.map e
  have small : log (Nat.card (Equiv.Perm J)) ≤ (s.P:ℝ)^2 :=
    permutation_size ((Nat.cast_le.mpr (Detection.card h)).trans h.chart.size)
  obtain ⟨A,a,gen,mem⟩ := graph_generators s.P_large size small
    (h.toSystem.toAction.exactOn short) jc trivial
  rw [coe] at gen
  refine ⟨A,a,gen,?_⟩
  intro x hx
  obtain ⟨p,q⟩ := mem x hx
  refine ⟨V.mono ?_ (V.words zero_le_one (by positivity : 0 ≤ (s.P:ℝ)^5) short p),q⟩
  rw [one_mul,mul_one]
  exact pow_le_pow_right₀ s.P1 (by decide)

theorem last_generators (h : Columns.Setting V 1 s.P D M e σ χ)
    (w : Columns.Common V 1 s.P D χ T R)
    (size : log (Nat.card G) ≤ (s.P:ℝ))
    {m : ℕ} (sol : Layers.term (⊤ : Subgroup G) m = ⊥) (cost : (4:ℝ)^m ≤ s.P)
    (A : Finset G) (a : A.Nonempty) (fixed : ∀ x ∈ A, Fixed V 1 s.P σ 10 x) :
    ∃ n : ℕ, n+2 ≤ ⌈10^7*s.ℓ⌉₊ ∧ ∃ B : Finset G,
      closure (B:Set G) = Layers.term (closure (A:Set G)) n ∧
      ∀ x ∈ B, Fixed V 1 s.P σ 20 x ∧ w.action h x = 1 := by
  have : Finite (Columns.Target χ T) := h.finite_target w.small
  have exactAction := w.exactOn h fixed
  have solubleA : Layers.term (closure (A:Set G)) m = ⊥ :=
    bot_unique ((Layers.mono le_top m).trans sol.le)
  have done := local_solubility exactAction a solubleA (Detection.column_size h w)
    (by linarith only [s.P_large]) cost
  let bound := Length.total (18 * log (s.P:ℝ) ^ 2)
  have jc : (4:ℝ)^(min m bound) ≤ s.P :=
    (pow_le_pow_right₀ (by norm_num) (min_le_left m bound)).trans cost
  obtain ⟨B,_,gen,mem⟩ := graph_generators s.P_large size (target_size h w)
    exactAction jc (target_end h w _ done)
  refine ⟨min m bound,(Nat.add_le_add_right (min_le_right m bound) 2).trans (budget s),B,gen,?_⟩
  intro x hx
  obtain ⟨p,q⟩ := mem x hx
  have long := ball_mono (pow_le_pow_right₀ s.P1 (by decide : 5 ≤ 40)) p
  refine ⟨⟨?_, (h.word_fixed fixed long).2⟩,q⟩
  have sub : A ⊆ V.sets (1*(s.P:ℝ)^10) := fun x hx => (fixed x hx).1
  apply V.mono _ (V.words (h.chart.nn 10) (by positivity : 0 ≤ (s.P:ℝ)^5) sub p)
  rw [one_mul,one_mul,← pow_add]
  exact pow_le_pow_right₀ s.P1 (by decide)

end Comparison

theorem compare {s : Scales}
    {G I J : Type} [Group G] [Finite G] [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {F : Finset G} (size : log (Nat.card G) ≤ (s.P:ℝ))
    {m : ℕ} (sol : Layers.term (⊤ : Subgroup G) m = ⊥) (cost : (4:ℝ)^m ≤ s.P)
    {M : G → Matrix I I ℂ} {D : Subgroup G} [D.Normal] {e : I → J} {σ : G → Equiv.Perm J}
    {χ : J → G → ℂˣ} (h : Columns.Setting (wordBalls F) 1 s.P D M e σ χ)
    (ctl : Layers.Controlled (wordBalls F) (1*(s.P:ℝ)^40) D)
    (cap : ∀ x, Within (wordBalls F) 1 s.P 30 x → x ∈ centralizer (D:Set G) → x ∈ D)
    (Z : Set G) (sub : Z ⊆ (F:Set G)) (H : Subgroup (Equiv.Perm J))
    (le : σ '' Z ⊆ (H:Set _))
    {j : ℕ} (jc : (4:ℝ)^j ≤ s.P) (done : Layers.term H j = ⊥) :
    Layers.term (closure Z) (j+⌈10^7*s.ℓ⌉₊) = ⊥ := by
  have sub' : Z ⊆ ((wordBalls F).sets 1 : Set G) :=
    sub.trans (Finset.coe_subset.mpr (subset_ball le_rfl))
  obtain ⟨A,a,gen,fixed⟩ := Comparison.fixed_generators h size Z sub' H le jc done
  obtain ⟨T,R,w⟩ := h.common
  obtain ⟨n,fit,B,genB,good⟩ := Comparison.last_generators h w size sol cost A a fixed
  have endB := Comparison.last h w ctl cap (B:Set G) good
  rw [Layers.add,← gen]
  apply bot_unique
  apply (Layers.decreasing _ fit).trans
  rw [Layers.add,← genB,endB]

end BabaiDiameter.LogLog.Depth
