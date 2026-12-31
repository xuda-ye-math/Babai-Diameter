import BabaiDiameter.LogLog.CycloJointSpace

/-! Normalize each difference by the joint character. This preserves the
vanishing and nonvanishing conditions on products. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Module.End

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {U : G →* Module.End ℂ E} {μ : G → ℂ} {h : ℕ}
  {χ : G →* ℂˣ} {W : Submodule ℂ E}

def normalized (U : G →* Module.End ℂ E) (μ : G → ℂ) (g : G) : Module.End ℂ E :=
  (μ g)⁻¹ • shift U μ g

theorem normalized_law (U : G →* Module.End ℂ E) (val : ∀ g, (χ g : ℂ) = μ g) :
    ProductLaw (normalized U μ) := by
  have plus (t : G) : normalized U μ t + 1 = (μ t)⁻¹ • U t := by
    have nz : μ t ≠ 0 := by rw [← val]; exact Units.ne_zero _
    rw [normalized,shift,smul_sub,inv_smul_smul₀ nz,sub_add_cancel]
  intro g k
  have eq : normalized U μ (g*k) + 1 = (normalized U μ g + 1) * (normalized U μ k + 1) := by
    rw [plus,plus,plus,← val,← val,← val,map_mul,map_mul,Units.val_mul,mul_inv,
      smul_mul_assoc,mul_smul_comm,smul_smul]
  apply add_right_cancel (b:=1)
  rw [eq,add_mul,mul_add,one_mul,mul_one]
  abel

theorem normalized_commute (comm : ∀ g k, Commute (U g) (U k)) (μ : G → ℂ) (g k : G) :
    Commute (normalized U μ g) (normalized U μ k) :=
  ((shift_commute comm μ g k).smul_left _).smul_right _

theorem normalized_prod (U : G →* Module.End ℂ E) (μ : G → ℂ) (w : List G) :
    (w.map (normalized U μ)).prod = (w.map μ).prod⁻¹ • (w.map (shift U μ)).prod := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,List.prod_cons,
      ih,normalized,mul_inv,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem normalized_depth (dep : Depth W (shift U μ) h) (val : ∀ g, (χ g : ℂ) = μ g) :
    Depth W (normalized U μ) h := by
  refine ⟨dep.pos,dep.le,?_,?_⟩
  · intro x hx w len
    rw [normalized_prod,LinearMap.smul_apply,dep.vanish x hx w len,smul_zero]
  · obtain ⟨x,hx,w,len,hp⟩ := dep.last
    have nz : (w.map μ).prod ≠ 0 := by
      apply List.prod_ne_zero
      intro mem
      obtain ⟨g,_,hg⟩ := List.mem_map.mp mem
      exact Units.ne_zero (χ g) ((val g).trans hg)
    refine ⟨x,hx,w,len,?_⟩
    rw [normalized_prod,LinearMap.smul_apply]
    exact smul_ne_zero (inv_ne_zero nz) hp

theorem shift_witness {S : Set G} {n : ℕ} (dep : Depth W (shift U μ) h)
    (gen : Subgroup.closure S = ⊤) (comm : ∀ g k, Commute (U g) (U k))
    (val : ∀ g, (χ g : ℂ) = μ g) (pos : 1 ≤ n) (power : ∀ t, χ t ^ n = 1) (g : G) :
    ∃ u : List G, (∀ s ∈ u, s ∈ S) ∧ u.length ≤ n * (h-1) ∧ χ u.prod = 1 ∧
      ∃ x ∈ W, (shift U μ (u.prod*g)^(h-1)) x ≠ 0 := by
  obtain ⟨u,mem,len,eq,x,hx,nz⟩ := top_witness (normalized_depth dep val) gen
    (normalized_law U val) (normalized_commute comm μ) χ pos power g
  refine ⟨u,mem,len,eq,x,hx,fun zero => nz ?_⟩
  rw [normalized,smul_pow,LinearMap.smul_apply,zero,smul_zero]

end BabaiDiameter.LogLog.Cyclo.Joint
