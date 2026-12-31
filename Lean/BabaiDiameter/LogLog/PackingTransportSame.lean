import BabaiDiameter.LogLog.PackingTransportBudget

/-! Equal block records give close targets on every commonly matched source. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing.Transport
open Real Finset
open scoped Classical

variable {I : Type} [DecidableEq I] [Fintype I] {D : Finset I} {b : I → I} {p : Law I}
  {σ τ : Equiv.Perm I} {k M : ℝ} {R S : I → I → Prop} {E F : Finset I} {ρ : I → I → ℝ}

omit [DecidableEq I] [Fintype I] in
private theorem images (refl : ∀ i, ρ i i = 0)
    (dist : ∀ i j a c, R i j → R a c → |ρ i a-ρ j c| ≤ 1/M^1000)
    {i j l : I} (x : R i j) (y : R i l) : ρ j l ≤ 1/M^1000 := by
  have e := dist _ _ _ _ x y
  rw [refl,zero_sub,abs_neg] at e
  exact (le_abs_self _).trans e

theorem same (big : 10^30 ≤ k) (large : k^120 ≤ M)
    (a : Match p D b M R σ E) (d : Match p D b M S τ F)
    (s : ∀ j ∈ D.image b, σ j ∈ D.image b) (t : ∀ j ∈ D.image b, τ j ∈ D.image b)
    (eq : extend (D.image b) σ = extend (D.image b) τ)
    (tri : ∀ i j l, ρ i l ≤ ρ i j + ρ j l) (symm : ∀ i j, ρ i j = ρ j i)
    (refl : ∀ i, ρ i i = 0)
    (small : ∀ i ∈ D, ∀ j ∈ D, b i = b j → ρ i j ≤ 1/k^120)
    (dist : ∀ i j a c, R i j → R a c → |ρ i a-ρ j c| ≤ 1/M^1000)
    (dist' : ∀ i j a c, S i j → S a c → |ρ i a-ρ j c| ≤ 1/M^1000) :
    p.pr (fun i => i ∈ D ∧ ¬ ((∃ j, R i j) ∧ (∃ j, S i j) ∧
      ∀ j l, R i j → S i l → ρ j l ≤ 1/k^30)) ≤ 1/k^30 := by
  refine (p.pr_le_add ?_).trans ((add_le_add a.1 d.1).trans (two_bad big large))
  rintro i ⟨hi,fail⟩
  by_cases he : i ∈ E
  · by_cases hf : i ∈ F
    · exfalso
      obtain ⟨x,hx,ix,bx⟩ := (a.2 i hi he).1
      obtain ⟨y,hy,iy,by'⟩ := (d.2 i hi hf).1
      have mem : b i ∈ D.image b := mem_image_of_mem _ hi
      have e : b x = b y := by rw [bx,by',← inside s mem,eq,inside t mem]
      refine fail ⟨⟨x,ix⟩,⟨y,iy⟩,?_⟩
      intro j l hj hl
      have path := (tri j y l).trans (add_le_add (tri j x y) le_rfl)
      have edge := images refl dist ix hj
      rw [symm] at edge
      exact path.trans ((add_le_add (add_le_add edge
        (small x hx y hy e)) (images refl dist' iy hl)).trans (diameter big large))
    · exact Or.inr ⟨hi,hf⟩
  · exact Or.inl ⟨hi,he⟩

end BabaiDiameter.LogLog.Packing.Transport
