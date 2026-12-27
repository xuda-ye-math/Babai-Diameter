import BabaiDiameter.Carriers.Spin
import BabaiDiameter.Carriers.Standard
import BabaiDiameter.Carriers.Geck
import BabaiDiameter.Carriers.Minuscule
import BabaiDiameter.Carriers.Special

/-! Only six classical families can fail the small-cover criterion. -/
set_option autoImplicit false
namespace BabaiDiameter.Carriers
open TauCeti LowDegree
variable {n : ℕ}

def width (f : ClassicalFamily) (r : ℕ) : ℕ :=
  match f with
  | .linear | .unitary => r+1
  | .symplectic => 2*r
  | .oddOrthogonal | .evenPlus | .evenMinus => 2^r

theorem branch (i : ValidLieTypeIndex) (large : ¬ Bounded i.Group) :
    ∃ (f : ClassicalFamily) (q : PrimePower),
    i.val = f.index i.rank q ∧ limit < width f i.rank := by
  obtain ⟨i,hv⟩ := i
  cases i with
  | A n q =>
    exact ⟨.linear,q,rfl,lt_of_not_ge (fun h => large (linear hv h))⟩
  | twistedA n q =>
    exact ⟨.unitary,q,rfl,lt_of_not_ge (fun h => large (unitary hv h))⟩
  | B n q =>
    exact ⟨.oddOrthogonal,q,rfl,lt_of_not_ge (fun h => large (odd hv h))⟩
  | C n q =>
    exact ⟨.symplectic,q,rfl,lt_of_not_ge (fun h => large (symplectic hv h))⟩
  | D n q =>
    exact ⟨.evenPlus,q,rfl,lt_of_not_ge (fun h => large (plus hv h))⟩
  | twistedD n q =>
    exact ⟨.evenMinus,q,rfl,lt_of_not_ge (fun h => large (minus hv h))⟩
  | E6 => exact (large (e6 hv)).elim
  | E7 => exact (large (e7 hv)).elim
  | E8 => exact (large (e8 hv)).elim
  | F4 => exact (large (f4 hv)).elim
  | G2 => exact (large (g2 hv)).elim
  | twistedE6 => exact (large (twistedE6 hv)).elim
  | trialityD4 => exact (large (triality hv)).elim
  | suzuki => exact (large (suzuki hv)).elim
  | reeG2 => exact (large (reeG2 hv)).elim
  | reeF4 => exact (large (reeF4 hv)).elim
  | tits => exact (large (tits hv)).elim

theorem rank_large (i : ValidLieTypeIndex) (large : ¬ Bounded i.Group) : 49 < i.rank := by
  obtain ⟨f,q,_,le⟩ := branch i large
  by_contra! low
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) low
  cases f <;> simp only [width,limit] at le <;> omega

end BabaiDiameter.Carriers
