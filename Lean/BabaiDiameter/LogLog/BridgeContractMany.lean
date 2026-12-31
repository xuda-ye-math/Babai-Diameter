import BabaiDiameter.LogLog.BridgeContractOne

/-! Iterate column restrictions and preserve all earlier diameter bounds. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
open Vtlean.NonVN

theorem iterate {G : Type} (F A : Finset G) (ne : A.Nonempty)
    (P : G → G → G → Prop) (cost : ℝ)
    (step : ∀ u ∈ F, ∀ H : Finset G, H.Nonempty → H ⊆ A →
      ∃ B : Finset G, B ⊆ H ∧ B.Nonempty ∧ log (H.card:ℝ)-cost ≤ log (B.card:ℝ) ∧
        ∀ y ∈ B, ∀ t ∈ B, P u y t) :
    ∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧
      log (A.card:ℝ)-(F.card:ℝ)*cost ≤ log (B.card:ℝ) ∧
      ∀ u ∈ F, ∀ y ∈ B, ∀ t ∈ B, P u y t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨A,Finset.Subset.refl _,ne,by simp,by simp⟩
  | @insert u F hu ih =>
    obtain ⟨H,h,hn,hl,hp⟩ := ih (fun j hj => step j (Finset.mem_insert_of_mem hj))
    obtain ⟨B,b,bn,bl,bp⟩ := step u (Finset.mem_insert_self _ _) H hn h
    refine ⟨B,b.trans h,bn,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hu,Nat.cast_add,Nat.cast_one]
      linarith only [hl,bl]
    · intro j hj y hy t ht
      rcases Finset.mem_insert.mp hj with rfl|k
      · exact bp y hy t ht
      · exact hp j k y (b hy) t (b ht)

variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w z : E d} {L M : List (Step G d)}
  {f r : ℝ}
  {F Y : Finset G} {x : G}

theorem many_columns (q : Path N U w z M) (lq : pathCost M ≤ N.allowance)
    (large : N.J ≤ f) (rp : 0 < r) (size : log ((ball Y N.columnLength).card:ℝ) ≤ 2*f)
    (a : Tests N U v L M f r F x Y) (A : Finset G) (ne : A.Nonempty) (sub : A ⊆ Y)
    (cols : ∀ u ∈ F, ∃ c : E d, ‖c‖ ≤ 3*N.growth*r ∧
      ∀ y ∈ A, ‖δ U w (twist u x y)-U (rot u y)⁻¹ c‖ ≤ r/N.R^7) :
    let D := forward (M.map Step.data)
    ∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧
      log (A.card:ℝ)-(F.card:ℝ)*N.loss 1 f ≤ log (B.card:ℝ) ∧
      ∀ u ∈ F, ∀ y ∈ B, ∀ t ∈ B,
        ‖D (δ U w (twist u x y))-D (δ U w (twist u x t))‖ ≤ 14*(r/N.R^5) := by
  intro D
  have op : ‖D‖ ≤ N.growth := q.derivative_le lq
  apply iterate F A ne _ (N.loss 1 f)
  intro u hu H hn h
  obtain ⟨c,cn,hc⟩ := cols u hu
  obtain ⟨B,b,bn,bl,bp⟩ := one_column (U := U) large rp size D op u c cn
    (fun y hy => ((a u hu).2 y hy).last) H hn (h.trans sub)
  have e (y : G) (hy : y ∈ B) :
      ‖D (δ U w (twist u x y))-D (U (rot u y)⁻¹ c)‖ ≤ r/N.R^5 := by
    rw [← map_sub]
    exact (D.le_opNorm _).trans ((mul_le_mul op (hc y (h (b hy))) (norm_nonneg _)
      N.growth_pos.le).trans (N.room_gain (by decide) N.growth_le rp.le))
  refine ⟨B,b,bn,bl,fun y hy t ht => ?_⟩
  exact (norm_compare (e y hy) (e t ht) (bp y hy t ht)).trans_eq (by ring)

end Contract

end BabaiDiameter.LogLog.Bridge
