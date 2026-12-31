import BabaiDiameter.LogLog.SimpleSections

/-! Lifting centralizers of perfect subgroups and removing the kernel. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Subgroup
open scoped commutatorElement

variable {G Q : Type*} [Group G] [Group Q] {B : ℝ}
  {D E H N : Subgroup G} {x : G}

theorem central_perfect (perfect : ⁅E,E⁆ = E) (le : E ≤ D)
    (norm : x ∈ Subgroup.normalizer (D : Set G))
    (test : ∀ y ∈ E, ⁅x,y⁆ ∈ Subgroup.centralizer (D : Set G)) :
    x ∈ Subgroup.centralizer (E : Set G) := by
  let f : E →* G :=
    { toFun := fun y => ⁅x,(y:G)⁆
      map_one' := by simp
      map_mul' := by
        intro a b
        have eq := mem_centralizer_iff.mp (test _ b.property) _ (le a.property)
        rw [coe_mul,commutatorElement_mul_right_eq_mul_conj,mul_assoc _ (a:G),eq,
          ← mul_assoc,mul_assoc _ (a:G),mul_inv_cancel,mul_one] }
  have inside : f.range ≤ D := by
    rintro _ ⟨a,rfl⟩
    have h := le a.property
    exact D.mul_mem ((mem_normalizer_iff.mp norm _).mp h) (D.inv_mem h)
  have cen : f.range ≤ Subgroup.centralizer (D:Set G) := by
    rintro _ ⟨a,rfl⟩
    exact test _ a.property
  have ab := commutator_eq_bot_iff_le_centralizer.mpr
    (show f.range ≤ Subgroup.centralizer (f.range : Set G) from cen.trans (centralizer_le inside))
  let _ : Group.IsPerfect E := Subgroup.isPerfect_iff.mpr perfect
  have bot : f.range = ⊥ := by
    rw [← Subgroup.map_top] at ab ⊢
    rw [← map_commutator,← _root_.commutator_def,Group.IsPerfect.commutator_eq_top] at ab
    exact ab
  apply mem_centralizer_iff.mpr
  intro y hy
  exact (commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (bot.le (show ⁅x,y⁆ ∈ f.range from ⟨⟨y,hy⟩,rfl⟩)))).symm

theorem centralizer_pull (f : G →* Q) (ker : f.ker ≤ Subgroup.centralizer (D:Set G))
    (perfect : ⁅E,E⁆ = E) (le : E ≤ D) (norm : x ∈ Subgroup.normalizer (D:Set G))
    (h : f x ∈ Subgroup.centralizer (E.map f : Set Q)) :
    x ∈ Subgroup.centralizer (E : Set G) := by
  apply central_perfect perfect le norm
  intro y hy
  apply ker
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact (mem_centralizer_iff.mp h _ ⟨y,hy,rfl⟩).symm

theorem centralizer_image_bot (f : G →* Q) (onto : Function.Surjective f) [D.Normal]
    (ker : f.ker = Subgroup.centralizer (D:Set G)) (perfect : ⁅D,D⁆ = D) :
    Subgroup.centralizer (D.map f : Set Q) = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨x,rfl⟩ := onto y
  apply Subgroup.mem_bot.mpr
  rw [← MonoidHom.mem_ker,ker]
  exact centralizer_pull f ker.le perfect le_rfl
    (by rw [normalizer_eq_top_iff.mpr inferInstance]; trivial) hy

theorem perfect_central (perfect : ⁅E,E⁆ = E) (le : E ≤ D)
    (cen : E ≤ Subgroup.centralizer (D : Set G)) : E = ⊥ :=
  perfect.symm.trans (commutator_eq_bot_iff_le_centralizer.mpr (cen.trans (centralizer_le le)))

variable [Finite G]

theorem small_centralizer (sub : N ≤ H)
    (cen : N ≤ Subgroup.centralizer (residual B H : Set G)) : Small B N :=
  perfect_central (deep_residual B N).perfect (residual_mono B sub) ((residual_le B N).trans cen)

theorem small_solvable (B : ℝ) (H : Subgroup G) [Group.IsSolvable H] : Small B H := by
  have sub (i : ℕ) : residual B H ≤ Layers.term H i := by
    induction i with
    | zero => exact residual_le ..
    | succ i ih => exact (deep_residual B H).perfect.ge.trans (commutator_mono ih ih)
  obtain ⟨i,hi⟩ := Layers.of_soluble H
  exact bot_unique ((sub i).trans hi.le)

theorem residual_image [Finite Q] (B : ℝ) (f : G →* Q) (surj : Function.Surjective f) :
    (residual B (⊤ : Subgroup G)).map f = residual B ⊤ := by
  rw [residual_map,map_top_of_surjective f surj]

theorem residual_image_centralizer [Finite Q] (B : ℝ) (f : G →* Q)
    (surj : Function.Surjective f)
    (ker : f.ker = Subgroup.centralizer (residual B (⊤ : Subgroup G) : Set G)) :
    Subgroup.centralizer (residual B (⊤ : Subgroup Q) : Set Q) = ⊥ := by
  rw [← residual_image B f surj]
  exact centralizer_image_bot f surj ker (deep_residual B _).perfect

end BabaiDiameter.LogLog
