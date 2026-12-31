import BabaiDiameter.LogLog.QuantumVectorsAction

/-! A binary mixture of the law and its image doubles the support
budget and realizes the midpoint of the two average states. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real Finset
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace PhaseVectors

variable {G I : Type} {d m : ℝ} {j J : ℕ}

def extend (μ : Law G) (f : G → G) :=
  (unif Bool).bind fun bit => if bit then μ else μ.map f

theorem extension (μ : Law G) (f : G → G) (X : G → Matrix I I ℂ) :
    mean (extend μ f) X = (1/2:ℝ) • (mean μ X + mean μ (fun x => X (f x))) := by
  rw [extend,mean_bind,mean_avg,avg,Fintype.sum_bool]
  simp only [mass_unif,Fintype.card_bool,Nat.cast_ofNat,ite_true,Bool.false_eq_true,ite_false,
    mean_map,smul_add]

theorem extension_or {μ : Law G} {f : G → G} {x : G} (hx : x ∈ (extend μ f).support) :
    x ∈ μ.support ∨ ∃ y ∈ μ.support, f y = x := by
  obtain ⟨b,_,hb⟩ := Law.mem_support_bind.mp hx
  cases b
  · exact Or.inr (Law.mem_support_map.mp hb)
  exact Or.inl hb

theorem extension_size {μ : Law G} (f : G → G) (few : μ.support.card ≤ 2^j) :
    (extend μ f).support.card ≤ 2^(j+1) := by
  have h : (extend μ f).support ⊆ μ.support ∪ μ.support.image f := by
    intro x hx
    rw [mem_union,mem_image]
    exact extension_or hx
  apply ((card_le_card h).trans (card_union_le _ _)).trans
  rw [pow_succ,mul_two]
  exact add_le_add few (card_image_le.trans few)

theorem support_step {C D : Finset G} {μ : Law G} {f : G → G}
    (s : μ.support ⊆ C) (inc : C ⊆ D) (maps : ∀ x ∈ C, f x ∈ D) :
    (extend μ f).support ⊆ D := by
  intro x hx
  rcases extension_or hx with h|⟨y,hy,rfl⟩
  · exact inc (s h)
  exact maps y (s hy)

variable [Group G] [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem rise (U : G →* Matrix I I ℂ) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (st : State ρ) (rank : (ρ.rank:ℝ) ≤ 2*d) (size : log (4*d) ≤ m)
    (big : 10^10 ≤ m) (ju : (J:ℝ) ≤ m^110) (μ : Law G) (few : μ.support.card ≤ 2^J)
    (f : G → G) (act : ((∃ a, ∀ x, f x = a*x) ∨
      (∃ g, (CFC.sqrt ρ*U g-U g*CFC.sqrt ρ).frobeniusNorm ≤ 1/m^400 ∧
        ∀ x, f x = g⁻¹*x*g))) :
    let X := fun x => project (U x*CFC.sqrt ρ)
    1/m^35 < (CFC.sqrt (mean μ X)-CFC.sqrt (mean μ (fun x => X (f x)))).frobeniusNorm^2 →
    entropy (mean μ X)+1/m^40 ≤ entropy (mean (extend μ f) X) := by
  intro X
  have s : State (mean μ X) := State.mean μ (fun x _ => project_unit st (uni x))
  have t : State (mean μ (fun x => X (f x))) := State.mean μ
    (fun x _ => project_unit st (uni (f x)))
  have h := image_loss U uni st rank size big ju μ few f act
  have ht := Plateau.midpoint s t
  rw [← extension μ f X] at ht
  intro z
  have lt := ((gap big).trans z.le).trans ht
  dsimp only at h
  change entropy (mean μ X)-entropy (mean μ (fun x => X (f x))) ≤ _ at h
  linarith only [lt,h]

end PhaseVectors
end BabaiDiameter.LogLog.Quantum
