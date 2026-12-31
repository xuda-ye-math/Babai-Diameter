import BabaiDiameter.LogLog.PackingConjMeasurement

/-! A good translation distinguishes the phases. Good conjugations give
the small-distortion part of an observation. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Packing
open Matrix Real Finset Quantum
open scoped ComplexOrder MatrixOrder Kronecker Classical

namespace Conj

variable {G I J : Type} {k d M T : ℝ}

variable [Fintype G] [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}
  {μ : Law G} {r : ℝ}

def orbit (μ : Law G) (ρ : Matrix I I ℂ) (U : G → Matrix I I ℂ) :=
  CFC.sqrt (avg μ (fun x => project (U x*CFC.sqrt ρ)))

theorem rows_good (st : State ρ) (rp : 0 < r) (w v : I → G → ℂ)
    (U W : G → Matrix I I ℂ)
    (left : ∀ x ∈ μ.support, U x = diagonal (fun i => w i x))
    (right : ∀ x ∈ μ.support, W x = diagonal (fun i => v i x))
    (le : (orbit μ ρ U - orbit μ ρ W).frobeniusNorm^2 ≤ r^3) :
    ∃ Q : I → Prop, (weights st).pr (fun i => ¬Q i) ≤ r ∧
      ∀ i j, Q i → Q j → |phaseDistance μ (w i) (w j)-phaseDistance μ (v i) (v j)| ≤ 2*r := by
  have eq (a : I → G → ℂ) (F : G → Matrix I I ℂ)
      (d : ∀ x ∈ μ.support, F x = diagonal (fun i => a i x)) :
      CFC.sqrt (avg μ (fun x => project (diagonal (fun i => a i x)*CFC.sqrt ρ))) =
        orbit μ ρ F := by
    rw [orbit,← mean_avg,← mean_avg]
    congr 1
    exact mean_congr μ (fun x hx => by rw [d x hx])
  obtain ⟨e,_,err,h⟩ := rows μ ρ st w v (δ := r^3) (by rw [eq _ U left,eq _ W right]; exact le)
  have small : (weights st).ex (fun i => e i^2) ≤ r^3 := by rwa [expectation]
  refine ⟨_,discard rp small,fun i j hi hj => ?_⟩
  rw [two_mul]
  exact (h i j (by rw [← mass st]; exact hi.1) (by rw [← mass st]; exact hj.1)).trans (add_le_add hi.2 hj.2)

variable [Group G] {U : G →* Matrix I I ℂ} {w : I → G → ℂ}

theorem detect (st : State ρ) (rp : 0 < r) (A : Finset G)
    (unit : ∀ i x, ‖w i x‖ = 1)
    (diag : ∀ x ∈ μ.support, U x = diagonal (fun i => w i x))
    (tests : ∀ a ∈ A, U a = diagonal (fun i => w i a))
    (good : ∀ a ∈ A, (orbit μ ρ U - orbit μ ρ (fun x => U (a*x))).frobeniusNorm^2 ≤ r^3) :
    ∃ Q : I → Prop, (weights st).pr (fun i => ¬Q i) ≤ (A.card:ℝ)*r ∧
      ∀ i j, Q i → Q j → ∀ a ∈ A,
        ‖w i a-w j a‖ ≤ 2*phaseDistance μ (w i) (w j) + 2*r := by
  let v (a : A) (i : I) (x : G) := w i a.val*w i x
  have d (a : A) (x : G) (hx : x ∈ μ.support) :
      U (a.val*x) = diagonal (fun i => v a i x) := by
    rw [map_mul,tests a a.property,diag x hx,diagonal_mul_diagonal]
  choose R miss dist using fun a : A =>
    rows_good st rp w (v a) U (fun x => U (a.val*x)) diag (d a) (good a a.property)
  refine ⟨fun i => ∀ a, R a i,?_,?_⟩
  · have q := (weights st).pr_exists_le_card_mul_const (E := fun a i => ¬R a i) miss
    rw [Fintype.card_coe] at q
    exact le_trans ((weights st).pr_mono (fun _ h => not_forall.mp h)) q
  intro i j hi hj a ha
  let a' : A := ⟨a,ha⟩
  have e := (abs_sub_le_iff.mp (dist a' i j (hi a') (hj a'))).2
  have l := phase_test μ (w i) (w j) (v a' i) (v a' j) (a := w i a)
    (fun x _ => unit i x) (unit j a) (fun _ _ => rfl) (fun _ _ => rfl)
  linarith only [e,l]

theorem observe (st : State ρ) (rp : 0 < r) (V : BallSystem G) (A C : Finset G)
    (unit : ∀ i x, ‖w i x‖ = 1) (uni : ∀ x, U x ∈ unitaryGroup I ℂ)
    (inc : ∀ x, x ∈ μ.support ∨ x ∈ A → x ∈ C)
    (inc' : ∀ g ∈ V.sets (2*M), ∀ x, x ∈ μ.support ∨ x ∈ A → g⁻¹*x*g ∈ C)
    (diag : ∀ x ∈ C, U x = diagonal (fun i => w i x))
    (shifted : ∀ g ∈ V.sets (2*M), ∀ x ∈ C, U (g⁻¹*x*g) = diagonal (fun i => shift w g i x))
    (tv : ∀ g ∈ V.sets (2*M), (U g*ρ*(U g)ᴴ-ρ).traceNorm ≤ r)
    (good : ∀ a ∈ A, (orbit μ ρ U - orbit μ ρ (fun x => U (a*x))).frobeniusNorm^2 ≤ r^3)
    (fine : ∀ g ∈ V.sets (2*M),
      (orbit μ ρ U - orbit μ ρ (fun x => U (g⁻¹*x*g))).frobeniusNorm^2 ≤ r^3) :
    Nonempty (Observations V A μ (weights st) w M r) := by
  have left (x : G) (hx : x ∈ μ.support) := diag x (inc x (Or.inl hx))
  obtain ⟨test,loss,det⟩ := detect st rp A unit left (fun a ha => diag a (inc a (Or.inr ha))) good
  choose R miss dist using fun g : V.sets (2*M) =>
    rows_good st rp w (shift w g.val) U (fun x => U (g.val⁻¹*x*g.val)) left
      (fun x hx => shifted _ g.property x (inc x (Or.inl hx))) (fine g g.property)
  refine ⟨⟨unit,fun g i => ∀ h : g ∈ V.sets (2*M), R ⟨g,h⟩ i,?_,?_,test,loss,det,
    measure st V μ A C inc inc' uni diag shifted tv⟩⟩
  · intro g hg
    refine le_trans ((weights st).pr_mono ?_) (miss ⟨g,hg⟩)
    exact fun _ h t => h (fun _ => t)
  exact fun g hg i j hi hj => dist ⟨g,hg⟩ i j (hi hg) (hj hg)

end Conj
end BabaiDiameter.LogLog.Packing
