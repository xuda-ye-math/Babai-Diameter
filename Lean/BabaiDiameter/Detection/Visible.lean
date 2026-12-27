import BabaiDiameter.Detection.Restriction
import BabaiDiameter.Sections.Perfect
import BabaiDiameter.Sections.Singleton

/-! Perfect factors are represented by deep words in the detected group. -/
set_option autoImplicit false
namespace BabaiDiameter.Detection
open Subgroup Blocks Phases Vtlean.NonVN
open Real (log log_le_log log_le_sub_one_of_pos)
open scoped commutatorElement
variable {G P L : Type*} [Group G] [Group P] [Group L]
  {V : BallSystem G} {s X Y k : ℝ} {S : Finset G} {q : G →* P} {ψ : G → L}

attribute [local irreducible] Length.stretch

open Sections
variable {ι : Type*} {T : ι → Type*} [∀ i, Group (T i)]
  [Finite ι] [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
  {A : Subgroup L} {m : ℕ}

/-- An element is supported on a factor after taking the specified derived term. -/
def Active (δ : A →* (∀ i, T i)) (m : ℕ) (i : ι) (u : A) : Prop :=
  u ∈ Layers.term ((factor T i).comap δ) m ∧ u ≠ 1

structure Visible (T : ι → Type*) [∀ i, Group (T i)] (A : Subgroup L)
    (m : ℕ) (test : L → Prop) : Prop where
  data : ∃ δ : A →* (∀ i, T i), Function.Surjective δ ∧ Layers.term δ.ker m = ⊥ ∧
    ∀ i, ∃ u : A, Active δ m i u ∧ test u.val

variable [Finite G] [Finite L] {δ : (Lifts.second S ψ).range →* (∀ i, T i)}
  {p : G →* (∀ i, T i)}

theorem active (na : ∀ i, ¬ IsMulCommutative (T i)) (r : Regime k X)
    (e : Lifts.Exact S (Length.stretch X ^ 40) ψ)
    (a : ∀ z, ∃ x ∈ S, p x = z) (small : log (Nat.card G) ≤ X)
    (eq : ∀ h, p (Lifts.first S ψ h) = δ ((Lifts.second S ψ).rangeRestrict h))
    (i : ι) : ∃ u, Active δ (Length.total X) i u ∧
      ∃ x ∈ ball S (Length.stretch X ^ 10), ψ x = u.val := by
  classical
  obtain ⟨v,nv⟩ := exists_ne (1:T i)
  let z := Pi.mulSingle i v
  have ne : z ≠ 1 := fun k => nv (by simpa only [z,Pi.mulSingle_eq_same,Pi.one_apply] using congrFun k i)
  let F := factor T i
  have := block_perfect na ({i} : Set ι)
  have sizeF := smaller (size a small) F
  obtain ⟨g,hg,m,pr⟩ := Width.deep _ F.subtype sizeF (Length.scale_large r)
    (Length.scale_le r) (Length.scale_cost r) (Lifts.graph_lift ψ a) F
    (fun x => x.2) ⟨z,inject_mem (Set.mem_singleton _) v⟩
  let f := (Lifts.second S ψ).rangeRestrict
  have k : δ (f g) = z := (eq g).symm.trans pr
  have mem : f g ∈ Layers.term (F.comap δ) (Length.total X) := by
    have b : (F.comap (p.comp (Lifts.first S ψ))).map f ≤ F.comap δ := by
      rintro _ ⟨x,hx,rfl⟩
      exact Subgroup.mem_comap.mpr (eq x ▸ (show p (Lifts.first S ψ x) ∈ F from hx))
    apply Layers.mono b
    rw [← Layers.map]
    exact ⟨g,m,rfl⟩
  have one : 1 ≤ Length.stretch X := r.xpos.trans (Length.scale_le r)
  exact ⟨f g,⟨mem,fun h => ne (k.symm.trans (by rw [h,map_one]))⟩,
    _,Lifts.projects (pow_nonneg (zero_le_one.trans one) _) hg,
    e.check (ball_mono (pow_le_pow_right₀ one (by decide : 10 ≤ 40)) hg)⟩

end BabaiDiameter.Detection
