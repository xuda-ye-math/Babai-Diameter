import BabaiDiameter.Sections.Tight

/-! Commuting residual phases give witnesses centralizing the chosen subgroup. -/
set_option autoImplicit false
namespace BabaiDiameter.Sections
open Subgroup Real
open scoped commutatorElement
variable {G H I : Type*} [Group G] [Group H]
variable {P : Type*} [Group P] {q : G →* P} {W : Subgroup G}
  {V : BallSystem G} {s r X Y : ℝ}

variable {D : Subgroup G} [D.Normal] {T : Set G}

theorem crossed {x y c : G} (comm : x*⁅y,c⁆ = ⁅y,c⁆*x) :
    ⁅x*y,c⁆ = ⁅y,c⁆*⁅x,c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,comm,mul_inv_cancel_right]

theorem centralizes {x y : G} (gen : Subgroup.closure T = D)
    (p : ∀ c ∈ T, x*⁅y,c⁆ = ⁅y,c⁆*x) (q : ∀ c ∈ T, y*⁅x,c⁆ = ⁅x,c⁆*y)
    (k : ∀ c ∈ T, ⁅y,c⁆*⁅x,c⁆ = ⁅x,c⁆*⁅y,c⁆) :
    ⁅x,y⁆ ∈ centralizer (D : Set G) := by
  have mem : (y*x)⁻¹*(x*y) ∈ centralizer (D : Set G) := by
    rw [← gen,centralizer_closure]
    apply mem_centralizer_iff.mpr
    intro c hc
    have eq := (crossed (p c hc)).trans ((k c hc).trans (crossed (q c hc)).symm)
    rw [commutatorElement_def,commutatorElement_def] at eq
    have e := congrArg (fun u => (y*x)⁻¹*u*c*(x*y)) eq
    group at e
    symm
    convert e using 1 <;> group
  have n : (centralizer (D : Set G)).Normal := inferInstance
  have z := n.conj_mem _ mem (y*x)
  rw [show y*x*((y*x)⁻¹*(x*y))*(y*x)⁻¹ = ⁅x,y⁆ by rw [commutatorElement_def]; group] at z
  exact z

theorem witness {S : Set G} {A : Subgroup P} (gen : Subgroup.closure T = D)
    (lift : ∀ a ∈ A, ∃ x ∈ V.sets r, x ∈ S ∧ q x = a)
    (inside : ∀ x ∈ S, ∀ c ∈ T, ⁅x,c⁆ ∈ D ⊓ centralizer (D : Set G))
    (comm : ∀ x ∈ S, ∀ y ∈ S, ∀ c ∈ T, x*⁅y,c⁆ = ⁅y,c⁆*x) :
    Witness V q A (centralizer (D : Set G)) r := by
  intro a ha b hb
  obtain ⟨x,hx,i,f⟩ := lift a ha
  obtain ⟨y,hy,j,g⟩ := lift b hb
  refine ⟨x,hx,y,hy,f,g,centralizes gen (comm x i y j) (comm y j x i) ?_⟩
  intro c hc
  exact mem_centralizer_iff.mp (inside x i c hc).2 _ (inside y j c hc).1

end BabaiDiameter.Sections
