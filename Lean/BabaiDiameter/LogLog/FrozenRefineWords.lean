import BabaiDiameter.LogLog.FrozenRefineMarked
import BabaiDiameter.LogLog.FrozenRefineSize

/-! A common set of short lifts for the two cases of refinement. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

variable {G I J C : Type} [Group G] {V : BallSystem G} {Z R j n : ℕ}
  {H B : Subgroup G} {l : G → ℝ}

structure WordData [Fintype J] (V : BallSystem G) (Z : ℕ)
    (norm : H ≤ Subgroup.normalizer (B : Set G)) (π : H → Equiv.Perm J) (μ : J → ℝ)
    (τ : FreeGroup (Fin n) →* H) : Prop where
  count : n ≤ 4*Z
  cost : ∀ u, (τ u).val ∈ V.sets (2*(Z:ℝ)^16*u.toWord.length)
  comm : ∀ u v x, induced norm τ u (induced norm τ v x) = induced norm τ v (induced norm τ u x)
  quotients :
    ∃ (Q : J → Type) (_ : ∀ i, CommGroup (Q i)) (_ : ∀ i, Finite (Q i))
      (b : ∀ i, FreeGroup (Fin n) →* Q i), (∀ i, Function.Surjective (b i)) ∧
      (∀ i, Nat.card (Q i) ≤ Fintype.card J) ∧
      (∀ i u, u.toWord.length ≤ Z^80 → (b i u = 1 ↔ π (τ u) i = i)) ∧
      ∀ i, ∑ k ∈ Finset.univ.filter
        (fun k => ¬Function.Surjective (fun u : FreeGroup (Fin n) => (b i u,b k u))),
        μ k ≤ 1/32

variable [Fintype J] {π : H → Equiv.Perm J} {μ : J → ℝ}
  {norm : H ≤ Subgroup.normalizer (B : Set G)} {τ : FreeGroup (Fin n) →* H}

theorem refine_words [Finite G] [Nonempty J] (large : 10^10 ≤ Z)
    (lo : 100 ≤ R) (slow : R^4000 ≤ Z) (size : Real.log (Nat.card G) ≤ (Z:ℝ))
    (few : Fintype.card J ≤ R) (nonneg : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (T : Finset G) (small : ∀ x ∈ T, x ∈ V.sets 1) (c : G → C)
    (eq : H = Subgroup.closure (diff T c))
    (depth : (4:ℝ)^j ≤ (Z:ℝ)^10)
    (trivial : Layers.term H (j+1) ≤ Subgroup.centralizer (B : Set G))
    (a : Compatible V Z (actionHom norm) π) :
    ∃ (C' : Type) (_ : Fintype C') (v : G → C') (n : ℕ) (τ : FreeGroup (Fin n) →* H),
      Real.log (Fintype.card C') ≤ 64*(Real.log R)^2 ∧ WordData V Z norm π μ τ ∧
      ∀ y : Additive B, (∀ u, induced norm τ u y = y) →
        Layers.term (Subgroup.closure (diff T (fun g => (c g,v g)))) j ≤
          Subgroup.centralizer {y.toMul.val} := by
  obtain ⟨D,short,rep⟩ := restrict_diff small eq
  have bound := paired_size norm lo slow few size
  have dim := slow_power lo slow few (by decide : 1 ≤ 4000)
  rw [pow_one] at dim
  obtain ⟨P,N,n,τ,points,ab,count,cost,image,quot,_,term⟩ :=
    paired_lifts V H D short (actionHom norm) π Z j large bound dim μ nonneg total depth
      (action_series norm trivial) a.mul a.central
  obtain ⟨v,sub⟩ := split_classes V H D short (actionHom norm) π Z large a.mul a.central T c rep P
  exact ⟨↥P → J,inferInstance,v,n,τ,record_size few P points,
    ⟨count,cost,induced_comm norm τ ab image,quot⟩,
    fun _ fix => term_central norm τ image term sub fix⟩

end BabaiDiameter.LogLog.Frozen
