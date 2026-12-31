import BabaiDiameter.LogLog.PackingOrbitDraw

/-! Three independent coordinate samples. Their union has an invariant
law and a bounded expected size. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Hit
open Equiv Finset
variable {I : Type} [Fintype I] {θ : ℝ}

abbrev Triple (I : Type) := I × I × I
abbrev Sets (I : Type) := Triple (Finset I)

def sample (I : Type) [Fintype I] (θ : ℝ) := (Orbit.draw I θ).map Orbit.chosen

def trials (I : Type) [Fintype I] (θ : ℝ) : Law (Sets I) :=
  (sample I θ).prod ((sample I θ).prod (sample I θ))

def union [DecidableEq I] (S : Sets I) := S.1 ∪ (S.2.1 ∪ S.2.2)

def accept (S : Sets I) (z : Triple I) : Prop :=
  z.1 ∈ S.1 ∧ z.2.1 ∈ S.2.1 ∧ z.2.2 ∈ S.2.2

theorem selected (nn : 0 ≤ θ) (le : θ ≤ 1) (x : I) :
    (sample I θ).pr (fun s => x ∈ s) = θ := by
  simpa only [sample,Law.pr_map,singleton_subset_iff,card_singleton,pow_one] using
    Orbit.hit nn le ({x} : Finset I)

theorem accepted (nn : 0 ≤ θ) (le : θ ≤ 1) (z : Triple I) :
    (trials I θ).pr (fun S => accept S z) = θ^3 := by
  let m := sample I θ
  rw [trials,show (fun S => accept S z) =
    fun S : Sets I => z.1 ∈ S.1 ∧ z.2.1 ∈ S.2.1 ∧ z.2.2 ∈ S.2.2 from rfl,
    Law.pr_prod_and m (m.prod m) (fun s => z.1 ∈ s) (fun s => z.2.1 ∈ s.1 ∧ z.2.2 ∈ s.2),
    Law.pr_prod_and m m (fun s => z.2.1 ∈ s) (fun s => z.2.2 ∈ s)]
  simp only [m,selected nn le]
  ring

private theorem sample_card (nn : 0 ≤ θ) (le : θ ≤ 1) :
    (sample I θ).ex (fun s => (s.card:ℝ)) = (Fintype.card I:ℝ)*θ := by
  have e : ∀ i : I, (Orbit.draw I θ).pr (fun x => x i = true) = θ :=
    fun i => (Law.pr_pi_apply (fun _ : I => coin θ) i (· = true)).trans (pr_coin nn le)
  rw [sample,Law.ex_map]
  unfold Orbit.chosen
  rw [Law.ex_card_filter (Orbit.draw I θ) univ (fun i x => x i = true)]
  simp [e]

variable [DecidableEq I]

theorem union_card (nn : 0 ≤ θ) (le : θ ≤ 1) :
    ((trials I θ).map union).ex (fun S => (S.card:ℝ)) ≤ 3*Fintype.card I*θ := by
  rw [Law.ex_map]
  let c (A : Finset I) := (A.card:ℝ)
  calc
    _ ≤ (trials I θ).ex (fun S => c S.1 + (c S.2.1 + c S.2.2)) := by
      apply Law.ex_mono
      intro S
      unfold union c
      exact_mod_cast (card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le S.2.1 S.2.2) _)
    _ = _ := by
      simp only [trials,Law.ex_prod,Law.ex_add,Law.ex_const,c,sample_card nn le]
      ring

private theorem sample_invariant (θ : ℝ) (e : Perm I) :
    (sample I θ).map (fun S => S.image e) = sample I θ := by
  let f := Equiv.arrowCongr e (Equiv.refl Bool)
  have inv : (Orbit.draw I θ).map f = Orbit.draw I θ := by
    symm
    apply Law.eq_map_of_mass_equiv
    intro x
    rw [Orbit.draw,Law.mass_pi,Law.mass_pi]
    exact e.symm.prod_comp (fun i => (coin θ).mass (x i))
  have eq (x : I → Bool) : (Orbit.chosen x).image e = Orbit.chosen (f x) := by
    ext i
    rw [mem_image]
    simp only [Orbit.chosen,mem_filter,mem_univ,true_and,f,Equiv.arrowCongr_apply,
      Function.comp_apply,Equiv.refl_apply]
    exact ⟨fun ⟨j,h,e'⟩ => e' ▸ (by simpa),fun h => ⟨e.symm i,h,e.apply_symm_apply i⟩⟩
  rw [sample,Law.map_map]
  simp only [eq]
  exact congrArg (fun m => Law.map m Orbit.chosen) inv

theorem invariant (θ : ℝ) (e : Perm I) :
    ((trials I θ).map union).map (fun S => S.image e) = (trials I θ).map union := by
  let f (A : Finset I) := A.image e
  let g (s : Sets I) : Sets I := (f s.1,f s.2.1,f s.2.2)
  have same : (trials I θ).map g = trials I θ := by
    unfold trials g
    rw [← Law.map_prod_map _ _ f (fun s : Finset I × Finset I => (f s.1,f s.2)),
      ← Law.map_prod_map _ _ f f]
    simp only [f,sample_invariant]
  rw [Law.map_map]
  have eq (s : Sets I) : (union s).image e = union (g s) := by simp [union,g,f,image_union]
  simp only [eq]
  exact congrArg (fun m => Law.map m union) same

end BabaiDiameter.LogLog.Packing.Hit
