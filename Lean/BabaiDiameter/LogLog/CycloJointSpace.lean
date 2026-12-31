import BabaiDiameter.LogLog.CycloTopWitness

/-! Simultaneous generalized eigenspaces and their scalar characters. -/
set_option autoImplicit false
noncomputable section

namespace BabaiDiameter.LogLog.Cyclo.Joint
open Module.End

variable {E G : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
  {U : G →* Module.End ℂ E} {μ : G → ℂ} {h : ℕ}

def space (U : G →* Module.End ℂ E) (μ : G → ℂ) : Submodule ℂ E :=
  ⨅ g, (U g).maxGenEigenspace (μ g)

def shift (U : G →* Module.End ℂ E) (μ : G → ℂ) (g : G) : Module.End ℂ E :=
  U g - μ g • 1

theorem shift_commute (comm : ∀ g k, Commute (U g) (U k)) (μ : G → ℂ) (g k : G) :
    Commute (shift U μ g) (shift U μ k) := by
  unfold shift
  exact ((comm g k).sub_left ((Commute.one_left _).smul_left _)).sub_right
    ((Commute.one_right _).smul_right _)

theorem space_le (U : G →* Module.End ℂ E) (μ : G → ℂ) (g : G) :
    space U μ ≤ (U g).maxGenEigenspace (μ g) :=
  iInf_le (fun t => (U t).maxGenEigenspace (μ t)) g

theorem shift_stable (comm : ∀ g k, Commute (U g) (U k)) (μ : G → ℂ) :
    Stable (space U μ) (shift U μ) := by
  intro s x hx
  apply (Submodule.mem_iInf _).mpr
  intro t
  obtain ⟨k,hk⟩ := (mem_maxGenEigenspace _ _ _).mp (space_le U μ t hx)
  apply (mem_maxGenEigenspace _ _ _).mpr
  refine ⟨k,?_⟩
  change ((shift U μ t)^k) (shift U μ s x) = 0
  rw [← mul_apply_eq_comp,((shift_commute comm μ t s).pow_left k).eq,mul_apply_eq_comp]
  exact (congrArg (shift U μ s) hk).trans (map_zero _)

theorem shift_vector {v : E} {g : G} (e : shift U μ g v = 0) :
    U g v = μ g • v := by
  rwa [shift,LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,sub_eq_zero] at e

theorem character {W : Submodule ℂ E} (dep : Depth W (shift U μ) h) :
    ∃ χ : G →* ℂˣ, ∀ g, (χ g : ℂ) = μ g := by
  obtain ⟨x,nx,hx⟩ := dep.common_kernel
  have e (g : G) := shift_vector (hx g)
  have un : μ 1 = 1 := by
    apply smul_left_injective ℂ nx
    dsimp only
    rw [← e,map_one,one_apply_eq_self,one_smul]
  have mul (g k : G) : μ (g*k) = μ g * μ k := by
    apply smul_left_injective ℂ nx
    dsimp only
    rw [← e,map_mul,mul_apply_eq_comp,e k,map_smul,e g,mul_comm,mul_smul]
  let χ : G →* ℂ := ⟨⟨μ,un⟩,mul⟩
  exact ⟨χ.toHomUnits,fun _ => rfl⟩

theorem has_eigen {W : Submodule ℂ E} (dep : Depth W (shift U μ) h) (g : G) :
    (U g).HasEigenvalue (μ g) := by
  obtain ⟨x,nx,hx⟩ := dep.common_kernel
  exact hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (shift_vector (hx g)),nx⟩)

variable [FiniteDimensional ℂ E]

theorem joint_depth (comm : ∀ g k, Commute (U g) (U k)) (ne : space U μ ≠ ⊥) :
    ∃ h, Depth (space U μ) (shift U μ) h := by
  refine depth_exists (shift_commute comm μ) (shift_stable comm μ) ?_ ne
  intro g
  refine ⟨Module.finrank ℂ E,?_⟩
  intro x hx
  have mem := space_le U μ g hx
  rwa [maxGenEigenspace_eq_genEigenspace_finrank,mem_genEigenspace_nat,LinearMap.mem_ker] at mem

theorem span_spaces (comm : ∀ g k, Commute (U g) (U k)) :
    ⨆ μ, space U μ = ⊤ :=
  iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    U (fun i j _ => comm i j) (fun i => iSup_maxGenEigenspace_eq_top (U i))

end BabaiDiameter.LogLog.Cyclo.Joint
