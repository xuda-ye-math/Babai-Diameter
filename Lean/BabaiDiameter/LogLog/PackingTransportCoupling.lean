import BabaiDiameter.LogLog.PackingBalance

/-! Agreement of the designated block permutations on the three marginals. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Transport
open Real Finset
open scoped Classical

variable {I X : Type} {D : Finset I} {b : I → I} {p : Law I}
  {R S T : I → I → Prop} {σ τ κ : Equiv.Perm I} {E F H : Finset I} {M : ℝ}

def Match (p : Law I) (D : Finset I) (b : I → I) (M : ℝ)
    (R : I → I → Prop) (σ : Equiv.Perm I) (E : Finset I) :=
  p.pr (fun i => i ∈ D ∧ i ∉ E) ≤ 1/M^3 ∧
  ∀ i ∈ D, i ∈ E → (∃ j ∈ D, R i j ∧ b j = σ (b i)) ∧ (∀ j ∈ D, R i j → b j = σ (b i))

def Coupled (p : Law I) (D : Finset I) (M : ℝ) (R S T : I → I → Prop) :=
  ∃ ν : Law (I × I × I), ν.map Prod.fst = p ∧ ν.map (fun x => x.2.1) = p ∧
    ν.map (fun x => x.2.2) = p ∧
    ν.pr (fun x => ¬ (R x.1 x.2.1 ∧ S x.2.1 x.2.2 ∧ T x.1 x.2.2)) ≤ 1/M^1000 ∧
    ν.pr (fun x => x.1 ∈ D ∧ x.2.1 ∉ D) ≤ 1/M^3 ∧
    ν.pr (fun x => x.1 ∈ D ∧ x.2.2 ∉ D) ≤ 1/M^3

private theorem union_bound (ν : Law X) (A B C D E F L : X → Prop) {x : ℝ}
    (a : ν.pr A ≤ x) (b : ν.pr B ≤ x) (c : ν.pr C ≤ x)
    (d : ν.pr D ≤ x) (e : ν.pr E ≤ x) (f : ν.pr F ≤ x)
    (imply : ∀ u, L u → ¬ A u → ¬ B u → ¬ C u → ¬ D u → ¬ E u → ¬ F u → False) :
    ν.pr L ≤ 6*x := by
  have u (Y Z : X → Prop) : ν.pr (fun i => Y i ∨ Z i) ≤ ν.pr Y + ν.pr Z :=
    ν.pr_le_add (fun _ h => h)
  have t : ν.pr (fun i => A i ∨ B i ∨ C i ∨ D i ∨ E i ∨ F i) ≤ x+(x+(x+(x+(x+x)))) := by
    refine (u _ _).trans (add_le_add a ((u _ _).trans (add_le_add b ?_)))
    refine (u _ _).trans (add_le_add c ((u _ _).trans (add_le_add d ?_)))
    exact (u _ _).trans (add_le_add e f)
  have m := ν.pr_mono (E := L) (E' := fun i => A i ∨ B i ∨ C i ∨ D i ∨ E i ∨ F i)
    (fun i h => by have j := imply i h; tauto)
  linarith only [m,t]

theorem failure (mp : 1 ≤ M) (a : Match p D b M R σ E) (d : Match p D b M S τ F)
    (e : Match p D b M T κ H) (couple : Coupled p D M R S T) :
    p.pr (fun i => i ∈ D ∧ τ (σ (b i)) ≠ κ (b i)) ≤ 6 / M^3 := by
  obtain ⟨ν,left,middle,_,bad,mid,last⟩ := couple
  have t := a.1
  have u := d.1
  have v := e.1
  rw [← left,Law.pr_map] at t v ⊢
  rw [← middle,Law.pr_map] at u
  have ge : 1/M^1000 ≤ 1/M^3 :=
    one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le mp) _)
      (pow_le_pow_right₀ mp (by decide))
  rw [← mul_one_div 6]
  refine union_bound ν _ _ _ _ _ _ _ (bad.trans ge) mid last t u v ?_
  rintro ⟨i,j,l⟩ ⟨di,ne⟩ h hj hl hi hj' hi'
  have ok : R i j ∧ S j l ∧ T i l := not_not.mp h
  have dj : j ∈ D := Classical.byContradiction fun n => hj ⟨di,n⟩
  have dl : l ∈ D := Classical.byContradiction fun n => hl ⟨di,n⟩
  have iE : i ∈ E := Classical.byContradiction fun n => hi ⟨di,n⟩
  have jF : j ∈ F := Classical.byContradiction fun n => hj' ⟨dj,n⟩
  have iH : i ∈ H := Classical.byContradiction fun n => hi' ⟨di,n⟩
  apply ne
  rw [← (a.2 i di iE).2 j dj ok.1,← (d.2 j dj jF).2 l dl ok.2.1,
    ← (e.2 i di iH).2 l dl ok.2.2]

end BabaiDiameter.LogLog.Packing.Transport
