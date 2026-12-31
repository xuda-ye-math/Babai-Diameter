import BabaiDiameter.LogLog.WindowSpectral
import BabaiDiameter.Transfer.Mass

namespace BabaiDiameter.LogLog.Window
open Real
variable {k X : ℝ}
namespace Cut
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)

noncomputable def angle := (regularAction G).angle c.E (h.witness i)

theorem occupation_angle (ρ : Law G)
    (le : minorWeight k X * (regularAction G).actionEnergy
        (signedOrbit (convolve h.smoothLaw ρ) (h.witness i)) c.E ≤
        stepWeight k X m * (regularAction G).actionEnergy s.stepLaw c.E) :
    (ρ.ex fun g => c.angle g ^ 2) ≤ 1 / radiusScale k X ^ 7 := by
  let Q := radiusScale k X
  have reg := h.reg
  have qp : 1 < Q := h.radius_exceeds
  have xp := reg.positive
  have lp := zero_lt_one.trans c.large
  have mp := minorWeight_pos k X
  let b := exp (188 * (k*log X))
  have bq : b = Q^188 := by
    unfold Q b radiusScale
    rw [← exp_nat_mul,Nat.cast_ofNat]
  have a : 1 < b := one_lt_exp_iff.mpr (mul_pos (by norm_num) reg.parameter_positive)
  have fit : b ≤ walkScale k X := by
    unfold b walkScale
    rw [exp_le_exp]
    linarith only [reg.parameter_positive]
  have dm := geometric_shorter h.letters a reg.walkScale_large fit
  have f : walkScale k X / b = Q^12 := by rw [bq]; exact reg.smoothing_factor
  rw [f] at dm
  apply ((regularAction G).angle_compare c.E (h.witness i) h.symmetry a dm ρ).trans
  rw [bq]
  have u := le.trans (mul_le_mul (reg.stepWeight_upper s.weight_index.le)
    c.step_energy ((regularAction G).actionEnergy_nonneg _ _) (by norm_num))
  have v : 21/10 * (8 * X^12 / l) ≤ minorWeight k X * (1 / (4*Q^19)) := by
    have geom := mul_le_mul_of_nonneg_right reg.minor_room (by positivity : 0 ≤ Q^19)
    have size := mul_le_mul_of_nonneg_left c.lower mp.le
    change 100 * X^12 * Q^19 ≤ minorWeight k X * Q * Q^19 at geom
    change minorWeight k X * Q^20 ≤ minorWeight k X * l at size
    field_simp
    linarith only [geom,size,mul_pos (pow_pos xp 12) (pow_pos (zero_lt_one.trans qp) 19)]
  have w := le_of_mul_le_mul_left (u.trans v) mp
  apply (add_le_add (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 2*Q^12))
    (mul_le_mul_of_nonneg_left c.auxiliary_energy (by positivity : 0 ≤ 8*Q^188))).trans
  change 2*Q^12*(1/(4*Q^19)) + 8*Q^188*(4*X^12/Q^196) ≤ 1/Q^7
  field_simp
  linarith only [show 64*X^12 ≤ Q from reg.angle_room]

theorem path_angle :
    (s.primaryVisits.ex fun g => c.angle g ^ 2) ≤ 1 / radiusScale k X ^ 7 ∧
    (s.translatedVisits.ex fun g => c.angle g ^ 2) ≤ 1 / radiusScale k X ^ 7 := by
  have u := s.step_component (fun y => (regularAction G).speed c.E y ^ 2) (fun _ => sq_nonneg _)
  exact ⟨c.occupation_angle _ u.2.2.2.2.1,c.occupation_angle _ u.2.2.2.2.2⟩

end Cut
end BabaiDiameter.LogLog.Window

namespace BabaiDiameter.LogLog.Window
open Real
variable {k X : ℝ}
namespace Cut
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)

noncomputable def test := (regularAction G).traceTest c.E (h.witness i)
noncomputable def envelope (g : G) := 8 * cutError k X ^ 2 * c.angle g ^ 2 + 2 * cutError k X ^ 4

theorem envelope_pos (g : G) : 0 ≤ c.envelope g := by unfold envelope; positivity

theorem test_step (g y : G) (hy : y ∈ A) :
    (c.test (y*g) - c.test g)^2 ≤ c.envelope g := by
  let U := regularAction G
  have an : 0 ≤ c.angle g := U.angle_nonneg _ _ _
  have en := U.speed_nonneg c.E y
  have le : |c.test (y*g) - c.test g| ≤ 2 * cutError k X * c.angle g + cutError k X ^ 2 := by
    apply (U.trace_step c.projection (h.witness i) g y).trans
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (c.letter_speed hy) (by norm_num)) an)
      (pow_le_pow_left₀ en (c.letter_speed hy) _)
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) le 2).trans
  unfold envelope
  linarith only [sq_nonneg (2 * cutError k X * c.angle g - cutError k X ^ 2)]

theorem small_envelope {ρ : Law G} (le : (ρ.ex fun g => c.angle g ^ 2) ≤ 1/radiusScale k X ^ 7) :
    ρ.ex c.envelope ≤ 10 * cutError k X ^ 2 * (1/radiusScale k X ^ 7) := by
  unfold envelope
  simp only [Law.ex_add,Law.ex_const_mul,Law.ex_const]
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg (cutError k X)),
    mul_le_mul_of_nonneg_left h.reg.cutError_tiny (sq_nonneg (cutError k X))]

theorem transfer {τ : Law G} (T : Tilt h.letters τ (2*walkScale k X) (pathCap X R j))
    (ang : ((h.visits (s.cap.le.trans (Nat.le_succ _)) T).ex fun g => c.angle g ^ 2) ≤
      1 / radiusScale k X ^ 7) :
    |τ.ex c.test - c.test 1| ≤ 1 / radiusScale k X := by
  have reg := h.reg
  have xp := reg.positive
  have qp := h.radius_exceeds
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (h.visits_transfer (s.cap.le.trans (Nat.le_succ _)) T c.test c.envelope
    c.test_step c.envelope_pos).trans
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (c.small_envelope ang) reg.pathBudget_pos.le)
    (by positivity : 0 ≤ X^9)).trans reg.transfer_room

theorem endpoint :
    |s.principal.ex c.test - c.test 1| ≤ 1 / radiusScale k X ∧
    |s.translated.ex c.test - c.test 1| ≤ 1 / radiusScale k X :=
  ⟨c.transfer s.primary_path c.path_angle.1,c.transfer s.translated_path c.path_angle.2⟩

end Cut
end BabaiDiameter.LogLog.Window

namespace BabaiDiameter.LogLog.Window
open Real
namespace Cut
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)

noncomputable def input (h : Run k X S v R A r) (i : ℕ) (g : G) := g*h.witness i*g⁻¹

theorem endpoint_displacement {τ : Law G} (le : |τ.ex c.test - c.test 1| ≤ 1/radiusScale k X) :
    (τ.ex fun g => (regularAction G).motion c.E (input h i g) ^ 2) ≤ 3/radiusScale k X := by
  have reg := h.reg
  have xp := reg.positive
  have qp := h.radius_exceeds
  apply ((regularAction G).motion_endpoint c.projection _ _ le).trans
  have rank : (c.E.rank:ℝ) ≤ X^2 := (Nat.cast_le.mpr c.rank.le).trans h.rank_max
  have up := pow_le_pow_left₀ ((regularAction G).motion_pos _ _) c.witness_motion 2
  apply (add_le_add_left (mul_le_mul up rank (Nat.cast_nonneg _) (sq_nonneg _))
    (2*(1/radiusScale k X))).trans
  have d : 4*X^2 ≤ radiusScale k X := by
    apply le_trans _ (reg.dominates_fixed (m:=3) (by norm_num))
    rw [pow_succ X 2,mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by linarith [reg.large]) (sq_nonneg X)
  field_simp
  linarith only [d]

def bad (g : G) : Prop :=
  minorWeight k X < (regularAction G).motion c.E (input h i g) ∨
  minorWeight k X < (regularAction G).motion c.E (input h i (g*h.conjugator i))

theorem rare : s.principal.pr c.bad ≤ selectionError k := by
  have a := c.endpoint_displacement c.endpoint.1
  have b := c.endpoint_displacement c.endpoint.2
  rw [Run.Selected.translated,Law.ex_map] at b
  apply bad_pair_probability s.principal (fun g => (regularAction G).motion c.E (input h i g))
    (fun g => (regularAction G).motion c.E (input h i (g*h.conjugator i))) (minorWeight_pos k X)
  apply le_trans (add_le_add a b)
  rw [← add_div,show (3:ℝ)+3 = 6 by norm_num]
  exact h.reg.motion_scale

end Cut
end BabaiDiameter.LogLog.Window

namespace BabaiDiameter.LogLog.Window
open Matrix Real
variable {G : Type} [Group G] [Fintype G]
open scoped commutatorElement
namespace Cut
variable [DecidableEq G] {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m} (c : Cut s l)

include s in
theorem conjugated_commutator (g : G) :
    g*h.witness (i+1)*g⁻¹ = ⁅input h i g,input h i (g*h.conjugator i)⁆ := by
  rw [(h.recurrence s.depth).2]
  exact (map_commutatorElement (MulAut.conj g) _ _).trans (by
    simp [input,MulAut.conj_apply,_root_.mul_assoc])

noncomputable def cost (h : Run k X S v R A r) (s : h.Selected i j m) (g : G) :=
  displacement s.vector (input h i g)^2 + displacement s.vector (input h i (g*h.conjugator i))^2

theorem good_energy {g : G} (good : ¬ c.bad g) :
    let y := g*h.witness (i+1)*g⁻¹
    (projected c.E s.vector y + projected c.E s.vector y⁻¹)/2 ≤
      50 * minorWeight k X ^ 2 * cost h s g := by
  have p := not_or.mp good
  have a := le_of_not_gt p.1
  have b := le_of_not_gt p.2
  dsimp only
  rw [conjugated_commutator (s:=s),commutatorElement_inv]
  unfold cost projected
  linarith only [projected_square s.vector c.projection a b,
    projected_square s.vector c.projection b a]

theorem exceptional_energy (g : G) :
    let y := g*h.witness (i+1)*g⁻¹
    (projected c.E s.vector y + projected c.E s.vector y⁻¹)/2 ≤
      quadratic v (h.witness (i+1)) s.center g := by
  let y := g*h.witness (i+1)*g⁻¹
  have le := projected_le c.projection s.vector y⁻¹
  rw [displacement_inv] at le
  change (projected c.E s.vector y + projected c.E s.vector y⁻¹)/2 ≤ displacement s.vector y^2
  linarith only [projected_le c.projection s.vector y,le]

end Cut
end BabaiDiameter.LogLog.Window

/-! The upper part of the first moment has uniformly small mass. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.Window
open Matrix Real
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {k X R l : ℝ} {S A : Finset G} {v : G → ℝ} {r i j m : ℕ}
  {h : Run k X S v R A r} {s : h.Selected i j m}
namespace Cut
variable (c : Cut s l)

theorem input_cost (s : h.Selected i j m) :
    minorWeight k X * s.principal.ex (cost h s) ≤ 5 * s.value := by
  have steps := s.step_component (fun g => displacement s.vector g ^ 2) (fun _ => sq_nonneg _)
  have a := steps.2.2.1
  have b := steps.2.2.2.1
  have from_input (μ : Law G) :
      (signedOrbit μ (h.witness i)).ex (fun y => displacement s.vector y^2) =
      μ.ex (fun g => displacement s.vector (input h i g) ^ 2) :=
    signedOrbit_even _ _ _ (fun y => by rw [displacement_inv])
  change minorWeight k X * (signedOrbit s.principal (h.witness i)).ex _ ≤
    stepWeight k X m * s.value at a
  change minorWeight k X * (signedOrbit s.translated (h.witness i)).ex _ ≤
    stepWeight k X m * s.value at b
  rw [from_input] at a
  rw [from_input,Run.Selected.translated,Law.ex_map] at b
  unfold cost
  rw [Law.ex_add]
  linarith only [a,b,mul_le_mul_of_nonneg_right
    (h.reg.stepWeight_upper s.weight_index.le) s.value_nonneg,s.value_nonneg]

theorem principal_projection :
    s.components.main.ex (projected c.E s.vector) ≤ 516 * selectionError k * s.value := by
  classical
  have reg := h.reg
  have mp := minorWeight_pos k X
  have mle : minorWeight k X ≤ selectionError k :=
    (reg.minorWeight_error s.weight_index.le).trans (mul_le_of_le_one_right
      reg.error_pos.le (weight_le _))
  have a := mul_le_mul_of_nonneg_left (input_cost s) mp.le
  have b := mul_le_mul_of_nonneg_right mle s.value_nonneg
  have u := s.principal_event c.small c.bad
  have v' := mul_le_mul_of_nonneg_right c.rare s.value_nonneg
  change (signedOrbit s.principal (h.witness (i+1))).ex _ ≤ _
  rw [signedOrbit_ex]
  apply le_trans (b:=s.principal.ex (fun g =>
    50 * minorWeight k X ^ 2 * cost h s g +
      if c.bad g then quadratic v (h.witness (i+1)) s.center g else 0))
  · apply s.principal.ex_mono
    intro g
    split
    · apply (c.exceptional_energy g).trans
      exact le_add_of_nonneg_left (by unfold cost; positivity)
    · next good => rw [add_zero]; exact c.good_energy good
  rw [Law.ex_add,Law.ex_const_mul]
  linarith only [a,b,u,v']

theorem original_projection : hs s.original c.E ≤ 716 * selectionError k * s.value := by
  rw [Run.Selected.original,projected_trace c.projection]
  have rem := (s.remainder_mono (projected_le c.projection s.vector)).trans (s.rest c.small)
  have nn := s.stepLaw.ex_nonneg (projected c.E s.vector) (fun _ => sq_nonneg _)
  apply (le_mul_of_one_le_left nn (stepWeight_min k X m)).trans
  unfold Run.Selected.remainder at rem
  linarith only [rem,c.principal_projection]

theorem spectral_mass : hs c.first c.E₀ ≤ 717 * selectionError k * s.value := by
  have dist : (c.E₀-c.E).frobeniusNorm ≤ selectionError k := by
    rw [frobeniusNorm_sub_comm]
    exact c.distance.trans h.reg.cut_distance_small
  have le := (hs_le s.original (c.E₀-c.E)).trans
    (mul_le_mul s.original_norm dist (frobeniusNorm_nonneg _) s.value_nonneg)
  rw [hs_sub] at le
  linarith only [le,c.mass_le,c.original_projection]

end Cut
end BabaiDiameter.LogLog.Window
