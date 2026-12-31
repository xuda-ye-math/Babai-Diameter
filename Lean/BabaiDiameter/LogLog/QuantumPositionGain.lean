import BabaiDiameter.LogLog.QuantumSuffixLaw

/-! The averaged spectral projection and the information gained at a
position of a finite ordered list. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]
  {V : BallSystem G} {M : G → Matrix ι ι ℂ} {P C : ℝ}

variable [Fintype G] [Nonempty ι]

namespace LabelData

variable (d : LabelData V M P C) {ps : List (Position V M P C)}
  {p : Position V M P C} {ν : Law (Matrix ι ι ℂ)} {m : ℕ}

include d

theorem position_gain (order : (p::ps).Pairwise Position.Before)
    (len : (ps.length:ℝ) ≤ P) (r : Prior (p::ps) ν m) (hm : (m:ℝ) ≤ P) :
    log p.k / (20*C) ≤
      entropy (choi (push (M ∘ p.x) p.uniform ν)) - entropy (choi ν) +
      (entropy (choi (d.tailLaw (p::ps))) - entropy (choi (d.tailLaw ps))) := by
  classical
  let := p.nonempty
  have hp := d.pos
  have comm (Q : Matrix (Fin p.k × ι) (Fin p.k × ι) ℂ) (pos : 0 ≤ Q) (ub : Q ≤ 1) :=
    And.intro (fun a => d.twirl_short (p.hx a).1 (p.hx a).2 Q pos ub)
      (fun a => d.twirl_short (p.hy a).1 (p.hy a).2 Q pos ub)
  have coeff : ∀ a b e f, a ≠ b → e ≠ f →
      ‖(p.σ * (W (M ∘ p.x) (M ∘ p.y) e b a)ᴴ *
        W (M ∘ p.x) (M ∘ p.y) f b a).trace‖ ≤ 1 / (Fintype.card (Fin p.k):ℝ) := by
    rw [Fintype.card_fin]
    exact p.coeff
  obtain ⟨dp,b,c⟩ := d.continuity_scale
  have h := label_gain p.uniform (d.shift p.H).law (d.x_unit p) (d.y_unit p) d.extended_unit
    (d.state_support p) d.cl p.state p.pos p.dom coeff (d.state_near p)
    (by positivity) (by positivity) comm (by simpa only [Fintype.card_fin] using p.k2) d.tiny
    (by simpa only [Fintype.card_fin] using d.tiny_k p.kp)
    (by simpa only [Fintype.card_fin] using p.large) p.small p.uniform_mass
    r.unit (d.tail_unit ps) ⟨dp,b.trans c⟩ (r.close d hm) (d.tail_close order len)
    (by simpa only [Fintype.card_fin] using d.entropy_error p.k2 p.kp)
  rw [tailLaw]
  simpa only [Fintype.card_fin] using h

end LabelData
end BabaiDiameter.LogLog.Quantum
