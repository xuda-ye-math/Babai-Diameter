import BabaiDiameter.LogLog.Chains
import BabaiDiameter.LogLog.Stalled

/-! Only the charged transitions are retained. Any sublist of their
intermediate layers still satisfies the nesting condition. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog

variable {s : Scales} {n m : ℕ}

abbrev Bill (s : Scales) := Frame s → Frame s → ℝ → Prop

def Ordered (f g : Fin n → Frame s) := ∀ i j, i < j → (f j).H ≤ (g i).H

theorem Ordered.limit {f g : Fin n → Frame s} (o : Ordered f g) (chains : s.Chains m)
    (strict : ∀ i, (f i).Strict (g i)) : n < m := by
  choose a ha b hb sub ne post using strict
  apply Drops.limit _ chains.1
  refine ⟨a,b,fun i => ⟨ha i,hb i⟩,ne,?_⟩
  intro i j ij
  exact (Subgroup.mem_centralizer_iff.mp (post i) _ (residual_mono _ (o i j ij) (sub j))).symm

namespace Bill
variable (B : Bill s)

def Bounded (m : ℕ) (K : ℝ) : Prop :=
  ∀ {n : ℕ}, n < m → ∀ (f g : Fin n → Frame s) (c : Fin n → ℝ), Ordered f g →
    (∀ i, B (f i) (g i) (c i)) → ∑ i, c i ≤ K

theorem subset {K : ℝ} (h : B.Bounded m K)
    (short : n < m) {f g : Fin n → Frame s} {c : Fin n → ℝ} (order : Ordered f g)
    (L : Finset (Fin n)) (valid : ∀ i ∈ L, B (f i) (g i) (c i)) : ∑ i ∈ L, c i ≤ K := by
  let e := L.orderEmbOfFin rfl
  have small : L.card < m := lt_of_le_of_lt (by simpa using Finset.card_le_univ L) short
  have sub := h small (f ∘ e) (g ∘ e) (c ∘ e)
    (fun i j ij => order _ _ (e.strictMono ij))
    (fun i => valid _ (L.orderEmbOfFin_mem rfl _))
  rw [← L.image_orderEmbOfFin_univ rfl,Finset.sum_image (L.orderEmbOfFin rfl).injective.injOn]
  exact sub

theorem combine {K T : ℝ} {B D : Bill s} (h : B.Bounded m K) (k : D.Bounded m T) :
    Bounded (fun f g c => B f g c ∨ D f g c) m (K+T) := by
  classical
  intro n short f g c o valid
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => B (f i) (g i) (c i))]
  exact add_le_add (subset B h short o _ (fun _ hi => (Finset.mem_filter.mp hi).2))
    (subset D k short o _ (fun i hi => (valid i).resolve_left (Finset.mem_filter.mp hi).2))

end Bill
