import BabaiDiameter.LogLog.BridgeContractFirstMoment

/-! A simultaneous first restriction and the resulting fixed columns. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

namespace Contract
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v w z : E d} {L M : List (Step G d)}
  {f r : ℝ}
  {F Y : Finset G} {x : G}

theorem tests_move (p : Path N U v w L) (lp : pathCost L ≤ N.allowance)
    (a : Tests N U v L M f r F x Y) (u : G) (hu : u ∈ F) :
    ‖δ U w (rot u x)‖ ≤ N.growth*r ∧ ∀ y ∈ Y, ‖δ U w (rot u y)‖ ≤ N.growth*r := by
  have move (g : G) (h : ‖δ U v g‖ ≤ r) : ‖δ U w g‖ ≤ N.growth*r :=
    (p.displacement_le lp g).trans (mul_le_mul_of_nonneg_left h N.growth_pos.le)
  exact ⟨move _ (a u hu).1.1,fun y hy => move _ ((a u hu).2 y hy).1⟩

theorem tests_twist (p : Path N U v w L) (lp : pathCost L ≤ N.allowance)
    (a : Tests N U v L M f r F x Y) (u : G) (hu : u ∈ F) (y : G) (hy : y ∈ Y) :
    ‖δ U w (twist u x y)‖ ≤ 3*N.growth*r := by
  obtain ⟨h,b⟩ := tests_move p lp a u hu
  rw [twist_eq]
  exact (twist_size U _ _ _).trans (by linarith only [h,b y hy])

theorem first (p : Path N U v w L) (lp : pathCost L ≤ N.allowance)
    (large : N.J ≤ f) (rp : 0 < r) (hi : r ≤ N.R^(0.335:ℝ))
    (fk : (F.card:ℝ) ≤ N.R^(0.002:ℝ)) (ne : Y.Nonempty)
    (a : Tests N U v L M f r F x Y) :
    ∃ A : Finset G, A ⊆ Y ∧ A.Nonempty ∧ log (Y.card:ℝ)-N.loss F.card f ≤ log (A.card:ℝ) ∧
      ∀ u ∈ F, ∃ c : E d, ‖c‖ ≤ 3*N.growth*r ∧
        ∀ y ∈ A, ‖δ U w (twist u x y)-U (rot u y)⁻¹ c‖ ≤ r/N.R^7 := by
  have : Nonempty ↥Y := ne.to_subtype
  let g := fun (u : ↥F) (y : ↥Y) => rot u.val y.val
  have bd (u : ↥F) (y : ↥Y) : ‖U (g u y) v-v‖ ≤ r := ((a _ u.property).2 _ y.property).1
  obtain ⟨μ,size,col⟩ := expansion p lp large rp (N.radius_le hi) g bd
  have choose (u : ↥F) : ∃ c : E d, ‖c‖ ≤ 3*N.growth*r ∧
      μ.ex (fun i : ↥Y => ‖δ U w (twist u.val x i.val)-U (g u i)⁻¹ c‖^2) ≤ (r/N.R^10)^2 := by
    obtain ⟨moment,A,na,err⟩ := col u
    refine ⟨δ U (w+A) (rot u.val x),?_,?_⟩
    · have k := (tests_move p lp a _ u.property).1
      rw [delta_add]
      change ‖A‖ ≤ N.growth*r at na
      exact (norm_add_le _ _).trans (by linarith only [k,na,delta_norm U A (rot u.val x)])
    · simp only [twist_eq]
      exact inverse_error μ _ moment large rp _ w A (rot u.val x) (g u)
        (a _ u.property).1.left err
  choose c hn he using choose
  let e := fun (u : ↥F) (i : ↥Y) => δ U w (twist u.val x i.val)-U (g u i)⁻¹ (c u)
  have fk' : (Fintype.card ↥F:ℝ) ≤ N.R^(0.002:ℝ) := by rwa [Fintype.card_coe]
  obtain ⟨A,sub,ha,count,h⟩ := prune (N := N) (f := f) μ e size fk' rp he
  rw [Fintype.card_coe] at count
  exact ⟨A,sub,ha,count,fun u hu => ⟨c ⟨u,hu⟩,hn _,fun y hy =>
    h ⟨u,hu⟩ ⟨y,sub hy⟩ hy⟩⟩

end Contract

end BabaiDiameter.LogLog.Bridge
