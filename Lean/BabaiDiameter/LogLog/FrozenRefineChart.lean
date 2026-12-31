import BabaiDiameter.LogLog.FrozenRefineAction
import BabaiDiameter.Blocks.Laws

/-! Restriction to the normalizer makes the subgroup normal. A unitary
change of basis then yields a local action with the original trace gap. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Frozen
open scoped Classical

variable {G I J C : Type} [Group G] {V : BallSystem G} {Z R j n : ℕ}
  {H B : Subgroup G} {l : G → ℝ}

abbrev ambient (B : Subgroup G) := Subgroup.normalizer (B : Set G)

abbrev base (B : Subgroup G) : Subgroup (ambient B) := B.subgroupOf (ambient B)

def embed (x : Additive B) : ambient B := Subgroup.inclusion Subgroup.le_normalizer x.toMul

theorem embed_inj : Function.Injective (embed (B:=B)) :=
  fun _ _ h => Additive.toMul.injective (Subtype.ext (congrArg (fun x : ambient B => x.val) h))

theorem embed_mem (x : Additive B) : embed x ∈ base B :=
  Subgroup.mem_subgroupOf.mpr x.toMul.property

abbrev reading (norm : H ≤ Subgroup.normalizer (B : Set G))
    (σ : ambient B → Equiv.Perm J) : H → Equiv.Perm J := σ ∘ Subgroup.inclusion norm

structure BlockData [Fintype I] [DecidableEq I] (V : BallSystem G) (Z : ℕ)
    (B : Subgroup G) [Fintype (ambient B)] (M : ambient B → Matrix I I ℂ)
    (e : I → J) (σ : ambient B → Equiv.Perm J) : Prop where
  action : Blocks.Action (V.restrict (ambient B)) ((Z:ℝ)^300) Z (base B) M e σ
  gap : ∀ g ∈ (V.restrict (ambient B)).sets ((Z:ℝ)^300*(Z:ℝ)^300), g ≠ 1 →
    (Fintype.card I:ℝ) ≤ (M g-1).frobeniusNorm^2

variable [Fintype I] [DecidableEq I] [Fintype (ambient B)]
  {M : ambient B → Matrix I I ℂ} {e : I → J} {σ : ambient B → Equiv.Perm J}
  {norm : H ≤ Subgroup.normalizer (B : Set G)} {τ : FreeGroup (Fin n) →* H}

theorem read_blocks (B : Subgroup G) [IsMulCommutative B] [Fintype (ambient B)]
    (A : G → Matrix I I ℂ) (chart : Blocks.Chart V ((Z:ℝ)^300) Z A)
    (gap : ∀ g ∈ V.sets ((Z:ℝ)^300*(Z:ℝ)^300), g ≠ 1 →
      (Fintype.card I:ℝ) ≤ (A g-1).frobeniusNorm^2) :
    ∃ (J : Type) (e : I → J) (σ : ambient B → Equiv.Perm J) (M : ambient B → Matrix I I ℂ),
      BlockData V Z B M e σ := by
  have ab : ∀ x ∈ base B, ∀ y ∈ base B, x*y = y*x := by
    intro x hx y hy
    exact Subtype.ext (setLike_mul_comm (Subgroup.mem_subgroupOf.mp hx)
      (Subgroup.mem_subgroupOf.mp hy))
  obtain ⟨U,u,J,e,σ,h⟩ := (chart.restrict (ambient B)).partition (base B) ab
  refine ⟨J,e,σ,_,h,?_⟩
  intro x hx ne
  rw [Blocks.frob_coord u]
  exact gap x.val (V.mem_restrict.mp hx) (fun eq => ne (Subtype.ext eq))

theorem BlockData.compatible (a : BlockData V Z B M e σ)
    (norm : H ≤ Subgroup.normalizer (B : Set G)) :
    Compatible V Z (actionHom norm) (reading norm σ) := by
  have win (x : H) (hx : InWindow V Z x) :
      Blocks.Within (V.restrict (ambient B)) ((Z:ℝ)^300) Z 90 (Subgroup.inclusion norm x) := by
    apply V.mem_restrict.mpr
    rw [← pow_add,show 300+90 = 390 by decide]
    exact hx
  constructor
  · intro x y hx hy hxy
    have mem := win _ hxy
    rw [map_mul] at mem
    unfold reading
    rw [Function.comp_apply,map_mul]
    exact a.action.mul (win _ hx) (win _ hy) mem
  · intro x hx h
    have central := (ker_action norm x).mp h
    apply a.action.central (win _ hx)
    intro y hy
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp central _ (Subgroup.mem_subgroupOf.mp hy))

end BabaiDiameter.LogLog.Frozen
