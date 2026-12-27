import BabaiDiameter.Local.Radii

/-! The local obstruction, uniform over the groups, ball systems and model dimensions.
Writing L = log X, the ambient ball has radius L^6. -/
set_option autoImplicit false
namespace BabaiDiameter
open Real Finset Matrix Testing
universe u v

def SparseCentralizers {G : Type*} [Group G] (A : Finset G) (b : ℝ) : Prop :=
  ∀ x ∈ A, x ≠ 1 → ∃ C : Finset G, (C.card:ℝ) ≤ exp b ∧
    ∀ y ∈ A, y*x = x*y → y ∈ C

theorem SparseCentralizers.mono {G : Type*} [Group G] {A B : Finset G} {b d : ℝ}
    (h : SparseCentralizers A b) (sub : B ⊆ A) (le : b ≤ d) :
    SparseCentralizers B d := by
  intro x hx ne
  obtain ⟨C,hC,r⟩ := h x (sub hx) ne
  exact ⟨C,hC.trans (exp_le_exp.mpr le),fun y hy => r y (sub hy)⟩

def LocalObstruction (c K : ℝ) : Prop :=
  ∀ {G : Type u} [Group G] [Fintype G] {I : Type v} [Fintype I] [DecidableEq I]
    (V : BallSystem G) {M : G → Matrix I I ℂ} {L W H ε : ℝ},
    K ≤ L → K ≤ W → W ≤ 5*L → K*W*L ≤ H →
    ((V.sets 1).card:ℝ) = exp H →
    ((V.sets (L^6)).card:ℝ) ≤ exp (H+H/10^6) →
    SparseCentralizers (V.sets (L^6)) (H/(K*W)) →
    LocalModel (V.sets (L^6)) ε M → ε ≤ exp (-(600*L)) →
    minCoeff M (V.sets 2) ≤ 1-c → minCoeff M (V.sets 2) < exp (1-W)

theorem local_obstruction {c : ℝ} (cp : 0 < c) (cu : c ≤ 1) :
    ∃ K : ℝ, 10^10 ≤ K ∧ LocalObstruction.{u,v} c K := by
  obtain ⟨C⟩ := constants cp
  refine ⟨C.K,C.basic,?_⟩
  intro G _ _ I _ _ V M L W H ε big wide top growth base volume central model err gap
  have w : Window C L W H ε := ⟨big,wide,top,growth,model.nonneg,err⟩
  have vol : Volume V w.scale (L^6) := by
    refine ⟨base,volume.trans w.volume,?_⟩
    intro x hx ne
    obtain ⟨A,sz,inc⟩ := central x hx ne
    exact ⟨A,sz.trans w.central,inc⟩
  have tight := (Nat.cast_le.mpr (card_le_card (V.mono w.five))).trans (volume.trans w.tight)
  by_contra! ge
  exact vol.obstruction w.param cp cu C.small C.enough w.count w.cost w.radius
    tight model ge gap

end BabaiDiameter
