import BabaiDiameter.LogLog.BridgeTableOutput

/-! A temporary list of conjugators gives a large set of simultaneous tests at the next center. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Bridge.Road

open MeasureTheory Set Filter ProbabilityTheory Real
open scoped Topology RealInnerProductSpace

open scoped Classical Pointwise
open Vtlean.NonVN
variable {G : Type} [Group G] [Fintype G] {d : ℕ}
  {N : Scale} {U : G →* (E d ≃ₗᵢ[ℝ] E d)} {v : E d} {f : ℝ}
variable (p : Road N U v f)

theorem temporary (fp : 0 < f) (tm : (10:ℝ)^N.m ≤ N.R) (i : ℕ) (lt : i < N.m)
    (F D : Finset G) (one : 1 ∈ F) (fo : ∀ a ∈ F, ‖U a v-v‖ ≤ N.R^(0.001:ℝ))
    (size : (F.card:ℝ)*D.card ≤ N.R^(0.002:ℝ))
    (sub : D ⊆ ball (p.table i F 1) (N.R^(0.001:ℝ)))
    (x : G) (hx : x ∈ p.table i F 1) (Y : Finset G) (y : Y ⊆ p.table i F 1)
    (ne : Y.Nonempty) (inj : Set.InjOn (fun a => a⁻¹*x*a) Y)
    (sz : N.R^4 < f → log ((ball Y ⌈N.R^30⌉₊).card:ℝ) ≤ 2*f) :
    ∃ V : Finset G, V ⊆ ball (p.table i F 1) 6 ∧ V.Nonempty ∧
      log (Y.card:ℝ)-f/N.R^2 ≤ log (V.card:ℝ) ∧
      ∀ u ∈ V, ∀ g ∈ D, g*u*g⁻¹ ∈ p.table (i+1) F (4/5) := by
  have b : ((F*D).card:ℝ) ≤ N.R^(0.002:ℝ) := by
    apply (Nat.cast_le.mpr (Finset.card_mul_le (s := F) (t := D))).trans
    rwa [Nat.cast_mul]
  obtain ⟨A,hA,an,hl,small⟩ := p.pair i lt (trial N i) (trial_pos N i) (trial_le N i)
    (F*D) b x Y ne sz (fun u hu g hg => p.product_test fp tm lt one fo sub hu
      (hg.elim (fun e => e.symm ▸ hx) (fun a => y a)))
  obtain ⟨t,ht⟩ := an
  let j := fun u : G => (t⁻¹*x*t)⁻¹*(u⁻¹*x*u)
  have mon : Set.InjOn j (A : Set G) := by
    intro a ha c hc eq
    exact inj (hA ha) (hA hc) (mul_left_cancel eq)
  have mem (u : G) (hu : u ∈ A) : j u ∈ ball (p.table i F 1) 6 :=
    p.six_letters hx (y (hA hu)) (y (hA ht))
  refine ⟨A.image j,?_,⟨j t,Finset.mem_image_of_mem j ht⟩,?_,?_⟩
  · intro u hu
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    exact mem a ha
  · rwa [Finset.card_image_of_injOn mon]
  · intro u hu g hg
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    exact p.output_mem fp one (sub hg) (mem a ha)
      (fun t' ht' => small (t'*g) (Finset.mul_mem_mul ht' hg) a ha t ht)

end BabaiDiameter.LogLog.Bridge.Road
