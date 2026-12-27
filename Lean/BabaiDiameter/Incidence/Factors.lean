import BabaiDiameter.Incidence.Port

/-! The ordered triple product and the factors on either side of its selected letter. -/
set_option autoImplicit false
namespace BabaiDiameter.Incidence
open Port

variable {H : Type*} [Group H] (y g : Port → H)

def letter (i : Port) := g i * y i * (g i)⁻¹

def product := letter y g first * letter y g middle * letter y g last

def front : Port → H
  | first => g first
  | middle => letter y g first * g middle
  | last => letter y g first * letter y g middle * g last

def back : Port → H
  | first => (g first)⁻¹ * letter y g middle * letter y g last
  | middle => (g middle)⁻¹ * letter y g last
  | last => (g last)⁻¹

def rear (i : Port) := (back y g i)⁻¹

def reverseY (i : Port) := (y (rev i))⁻¹

theorem rear_front (i : Port) :
    rear y g i = front (reverseY y) (g ∘ rev) (rev i) := by
  cases i <;> simp [rear,back,front,letter,rev,reverseY,mul_assoc]

theorem factor (i : Port) : front y g i * y i * back y g i = product y g := by
  cases i <;> simp [front,back,product,letter,mul_assoc]

theorem middle_left :
    (front y g middle)⁻¹ * front y g first = (g middle)⁻¹ * g first * (y first)⁻¹ := by
  simp [front,letter,mul_assoc]

theorem middle_right :
    (front y g middle)⁻¹ * front y g last = y middle * (g middle)⁻¹ * g last := by
  simp [front,letter,mul_assoc]

theorem first_left :
    (front y g first)⁻¹ * front y g middle = y first * (g first)⁻¹ * g middle := by
  simp [front,letter,mul_assoc]

theorem first_right :
    (front y g first)⁻¹ * front y g last =
      y first * (g first)⁻¹ * (letter y g middle * g last) := by
  simp [front,letter,mul_assoc]

theorem last_left :
    (front y g last)⁻¹ * front y g first =
      (g last)⁻¹ * ((letter y g middle)⁻¹ * g first * (y first)⁻¹) := by
  simp [front,letter,mul_assoc]

theorem last_right :
    (front y g last)⁻¹ * front y g middle = (g last)⁻¹ * (g middle * (y middle)⁻¹) := by
  simp [front,letter,mul_assoc]


end BabaiDiameter.Incidence
