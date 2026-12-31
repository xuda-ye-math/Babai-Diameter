import BabaiDiameter.LogLog.PackingConjRepresentatives

/-! Relations between compressed phase labels, and the compatible
three-point couplings obtained by passing to these labels. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Group G] [Fintype G] {r : ℝ} {A : Finset G} {μ : Law G} {p : Law I}
  {w : I → G → ℂ} {V : BallSystem G}

def shift (w : I → G → ℂ) (g : G) (i : I) (x : G) := w i (g⁻¹*x*g)

def Hit (μ : Law G) (A : Finset G) (w : I → G → ℂ) (g : G) (i j : I) : Prop :=
  ∀ x, x ∈ μ.support ∨ x ∈ A → w j x = shift w g i x

structure Observations (V : BallSystem G) (A : Finset G) (μ : Law G) (p : Law I)
    (w : I → G → ℂ) (M r : ℝ) where
  unit : ∀ i x, ‖w i x‖ = 1
  qual : G → I → Prop
  exc : ∀ g ∈ V.sets (2*M), p.pr (fun i => ¬qual g i) ≤ r
  distortion : ∀ g ∈ V.sets (2*M), ∀ i j, qual g i → qual g j →
    |phaseDistance μ (w i) (w j)-phaseDistance μ (shift w g i) (shift w g j)| ≤ 2*r
  test : I → Prop
  loss : p.pr (fun i => ¬test i) ≤ (A.card:ℝ)*r
  detect : ∀ i j, test i → test j → ∀ a ∈ A,
    ‖w i a-w j a‖ ≤ 2*phaseDistance μ (w i) (w j) + 2*r
  sample : ∀ g ∈ V.sets (2*M), ∀ h ∈ V.sets (2*M), h*g ∈ V.sets (2*M) →
    ∃ ν : Law (I × I × I), ν.map Prod.fst = p ∧ ν.map (fun x => x.2.1) = p ∧
      ν.map (fun x => x.2.2) = p ∧
      ν.pr (fun x => ¬ (Hit μ A w g x.1 x.2.1 ∧ Hit μ A w h x.2.1 x.2.2 ∧
        Hit μ A w (h*g) x.1 x.2.2)) ≤ 2*r

structure Compression (μ : Law G) (p : Law I) (w : I → G → ℂ) (J : Type) (r : ℝ) where
  W : J → G → ℂ
  τ : I → J
  pos : ∀ j, 0 < (p.map τ).mass j
  unit : ∀ j x, ‖W j x‖ = 1
  loss : p.pr (fun i => ¬phaseDistance μ (w i) (W (τ i)) ≤ r) ≤ 2*r

variable (O : Observations V A μ p w M r) (D : Compression μ p w J r)

def Near (D : Compression μ p w J r) (i : I) := phaseDistance μ (w i) (D.W (D.τ i)) ≤ r

def Link (O : Observations V A μ p w M r) (D : Compression μ p w J r) (g : G) (i j : I) :=
  O.qual g i ∧ Near D i ∧ Near D j ∧ Hit μ A w g i j

def relation (O : Observations V A μ p w M r) (D : Compression μ p w J r) (g : G) (l l' : J) :=
  ∃ i j, D.τ i = l ∧ D.τ j = l' ∧ Link O D g i j

def metric (D : Compression μ p w J r) (a b : J) := phaseDistance μ (D.W a) (D.W b)

omit [Group G] in
theorem approximate {i j : I} (hi : Near D i) (hj : Near D j) :
    |phaseDistance μ (w i) (w j) - metric D (D.τ i) (D.τ j)| ≤ 2*r := by
  unfold Near at hi hj
  unfold metric
  have l := phase_four μ (w i) (D.W (D.τ i)) (D.W (D.τ j)) (w j)
  have u := phase_four μ (D.W (D.τ i)) (w i) (w j) (D.W (D.τ j))
  rw [phase_symm μ (D.W (D.τ j)) (w j)] at l
  rw [phase_symm μ _ (w i)] at u
  exact abs_sub_le_iff.mpr ⟨by linarith only [l,hi,hj],by linarith only [u,hi,hj]⟩

theorem distort (g : G) (hg : g ∈ V.sets (2*M)) (a b c e : J)
    (left : relation O D g a b) (right : relation O D g c e) :
    |metric D a c-metric D b e| ≤ 6*r := by
  obtain ⟨i,j,rfl,rfl,qi,ni,nj,hi⟩ := left
  obtain ⟨l,t,rfl,rfl,ql,nl,nt,hl⟩ := right
  have err := O.distortion g hg i l qi ql
  rw [← phase_congr μ (w j) (w t) (shift w g i) (shift w g l)
    (fun x hx => hi x (Or.inl hx)) (fun x hx => hl x (Or.inl hx))] at err
  have e := (abs_sub_le_iff.mp err)
  have a := abs_sub_le_iff.mp (approximate D ni nl)
  have b := abs_sub_le_iff.mp (approximate D nj nt)
  apply abs_sub_le_iff.mpr
  constructor <;> linarith only [e.1,e.2,a.1,a.2,b.1,b.2]

theorem sample_links (g : G) (hg : g ∈ V.sets (2*M)) (h : G) (hh : h ∈ V.sets (2*M))
    (hp : h*g ∈ V.sets (2*M)) :
    ∃ ν : Law (I × I × I), ν.map Prod.fst = p ∧ ν.map (fun x => x.2.1) = p ∧
      ν.map (fun x => x.2.2) = p ∧
      ν.pr (fun x => ¬ (Link O D g x.1 x.2.1 ∧ Link O D h x.2.1 x.2.2 ∧
        Link O D (h*g) x.1 x.2.2)) ≤ 11*r := by
  obtain ⟨ν,l,m,u,fail⟩ := O.sample g hg h hh hp
  refine ⟨ν,l,m,u,?_⟩
  have transfer (f : I × I × I → I) (hf : ν.map f = p) (E : I → Prop)
      {b : ℝ} (hE : p.pr (fun i => ¬ E i) ≤ b) :
      ν.pr (fun x => ¬ E (f x)) ≤ b := by
    rw [← hf,Law.pr_map] at hE
    exact hE
  have n : p.pr (fun i => ¬ Near D i) ≤ 2*r := D.loss
  have combine {E F : I × I × I → Prop} {a b : ℝ} (he : ν.pr E ≤ a) (hf : ν.pr F ≤ b) :
      ν.pr (fun x => E x ∨ F x) ≤ a+b := (ν.pr_or_le E F).trans (add_le_add he hf)
  have qual := combine (transfer _ l _ (O.exc g hg))
    (combine (transfer _ m _ (O.exc h hh)) (transfer _ l _ (O.exc (h*g) hp)))
  have near := combine (transfer _ l _ n) (combine (transfer _ m _ n) (transfer _ u _ n))
  have ub := add_le_add fail (combine qual near)
  refine le_trans ?_ (ub.trans (by linarith))
  apply ν.pr_le_add
  intro x bad
  by_cases b : Hit μ A w g x.1 x.2.1 ∧ Hit μ A w h x.2.1 x.2.2 ∧ Hit μ A w (h*g) x.1 x.2.2
  · right
    unfold Link at bad
    tauto
  exact Or.inl b

end Conj
end BabaiDiameter.LogLog.Packing
