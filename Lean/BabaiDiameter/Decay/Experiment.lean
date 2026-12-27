import BabaiDiameter.Decay.Bounds

/-! Independent incidence choices and conditioning on all other vertices. -/
set_option autoImplicit false
namespace BabaiDiameter.Decay
open Incidence Incidence.Port Mixing Module Submodule Natural Flags Observe Vtlean.NonVN
variable {b : ℕ} {H K V : Type*} [Group H] [Field K] [AddCommGroup V] [Module K V]

noncomputable def law (b : ℕ) (μ : Law H) : Law (FieldAt b H) :=
  Law.pi fun _ => triple μ

abbrev Recipe (b : ℕ) (H : Type*) := Vertex b → (Port → H) → Port → H

def build (f : Recipe b H) (g : FieldAt b H) : FieldAt b H := fun v => f v (g v)

omit [Group H] in
theorem supported {μ : Law H} {g : FieldAt b H} (h : g ∈ (law b μ).support) (v : Vertex b) (i : Port) :
    g v i ∈ μ.support :=
  Law.mem_support_pi.mp (show g v ∈ (triple μ).support from Law.mem_support_pi.mp h v) i

variable {ρ : H →* (V ≃ₗ[K] V)} {μ : Law H}
  {C : FieldAt b (Submodule K V)} {f : Recipe b H}

theorem local_bound (lim : ∀ v, Limited ρ μ (C v) (f v)) {l : ℕ} (le : l+1 ≤ b)
    (v : Vertex b) (i : Port) (j : ℕ) :
    (law b μ).ex (fun g => dim (C v i ⊓
      incoming ρ (build f g v) (flag ρ C (build f g) l) v i j)) ≤
      ((law b μ).ex (fun g => dim (flag ρ C (build f g) l (cross v (left i)) (left i) j)) +
       (law b μ).ex (fun g => dim (flag ρ C (build f g) l (cross v (right i)) (right i) j)))/64 := by
  classical
  rw [← Law.ex_add,← Law.ex_div_const]
  unfold law
  conv_lhs => rw [Law.ex_pi_update _ v]
  apply Law.ex_mono
  intro g
  apply le_trans _ (lim v i _ _)
  apply le_of_eq
  apply Law.ex_congr
  intro x
  have same (u : Vertex b) (ne : u ≠ v) : build f (Function.update g v x) u = build f g u := by
    simp only [build,Function.update_of_ne ne]
  have atv : build f (Function.update g v x) v = f v x := by simp [build]
  rw [atv,incoming,unaffected (ρ:=ρ) (C:=C) (i:=left i) same le,
    unaffected (ρ:=ρ) (C:=C) (i:=right i) same le]


end BabaiDiameter.Decay
