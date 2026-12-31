import BabaiDiameter.LogLog.BridgeContractMany

/-! The second expansion cancels its common center when two surviving labels are compared. -/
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

omit [Fintype G] in
theorem center_difference (D : E d →L[ℝ] E d) (m A y t : E d) {s : ℝ} (sp : 0 < s) :
    (A+s • D (s⁻¹ • y-m))-(A+s • D (s⁻¹ • t-m)) = D y-D t := by
  rw [add_sub_add_left_eq_sub,←smul_sub,←map_sub,sub_sub_sub_cancel_right,←smul_sub,
    ←map_smul,smul_inv_smul₀ sp.ne',map_sub]

theorem second (p : Path N U v w L) (q : Path N U w z M)
    (lp : pathCost L ≤ N.allowance) (lq : pathCost M ≤ N.allowance)
    (large : N.J ≤ f) (rp : 0 < r) (hi : r ≤ N.R^(0.335:ℝ))
    (fk : (F.card:ℝ) ≤ N.R^(0.002:ℝ)) (a : Tests N U v L M f r F x Y)
    (B : Finset G) (ne : B.Nonempty) (sub : B ⊆ Y)
    (diam : ∀ u ∈ F, ∀ y ∈ B, ∀ t ∈ B,
      ‖forward (M.map Step.data) (δ U w (twist u x y))-
        forward (M.map Step.data) (δ U w (twist u x t))‖ ≤ 14*(r/N.R^5)) :
    ∃ H : Finset G, H ⊆ B ∧ H.Nonempty ∧
      log (B.card:ℝ)-N.loss F.card f ≤ log (H.card:ℝ) ∧ Tight N U z r F x H := by
  have : Nonempty ↥B := ne.to_subtype
  let D := forward (M.map Step.data)
  let s := 3*N.growth*r
  have sp : 0 < s := mul_pos (mul_pos (by norm_num) N.growth_pos) rp
  let g := fun (u : ↥F) (i : ↥B) => twist u.val x i.val
  have bd (u : ↥F) (i : ↥B) : ‖U (g u i) w-w‖ ≤ s :=
    tests_twist p lp a _ u.property _ (sub i.property)
  obtain ⟨μ,size,col⟩ := expansion q lq large sp (N.radius_three hi) g bd
  let m := fun u => ∑ i, μ.mass i • (s⁻¹ • δ U w (g u i))
  let lin := fun u i => s • D (s⁻¹ • δ U w (g u i)-m u)
  have select (u : ↥F) : ∃ A : E d,
      μ.ex (fun i => ‖δ U z (g u i)-A-lin u i‖^2) ≤ (r/N.R^10)^2 := by
    obtain ⟨_,A,_,e⟩ := col u
    exact ⟨A,e.trans (pow_le_pow_left₀ (div_nonneg sp.le (pow_nonneg N.Rp.le _))
      (N.noise_second rp) 2)⟩
  choose A err using select
  let e := fun u i => δ U z (g u i)-A u-lin u i
  have fk' : (Fintype.card ↥F:ℝ) ≤ N.R^(0.002:ℝ) := by rwa [Fintype.card_coe]
  obtain ⟨H,h,hn,hl,small⟩ := prune (N := N) (f := f) μ e size fk' rp err
  rw [Fintype.card_coe] at hl
  refine ⟨H,h,hn,hl,?_⟩
  have close (u : ↥F) (i : ↥B) (hi : i.val ∈ H) :
      ‖δ U z (g u i)-(A u+lin u i)‖ ≤ r/N.R^7 := by
    rw [←sub_sub]
    exact small u i hi
  intro u hu y hy t ht
  have e0 := diam u hu y (h hy) t (h ht)
  have e1 : ‖(A ⟨u,hu⟩+lin ⟨u,hu⟩ ⟨y,h hy⟩)-(A ⟨u,hu⟩+lin ⟨u,hu⟩ ⟨t,h ht⟩)‖ ≤
      14*(r/N.R^5) := by
    unfold lin
    rw [center_difference _ _ _ _ _ sp]
    exact e0
  have k := norm_compare (close ⟨u,hu⟩ ⟨y,h hy⟩ hy) (close ⟨u,hu⟩ ⟨t,h ht⟩ ht) e1
  apply k.trans
  have n := N.room_gain (by decide : 3+1 ≤ 5) (by linarith only [N.R_large] : 16 ≤ N.R) rp.le
  linarith only [n,N.room_mono (by decide : 5 ≤ 7) rp.le]

end Contract

end BabaiDiameter.LogLog.Bridge
