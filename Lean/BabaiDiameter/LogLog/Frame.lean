import BabaiDiameter.LogLog.Initial
import BabaiDiameter.LogLog.Table

/-! Short generation is tested in the quotient. Lifting to the original
subgroup recovers the same residual even when its short elements do not
generate the whole subgroup. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog
open Real Subgroup Layers Vtlean.NonVN
open scoped Classical

def Scales.short (s : Scales) := 2*(s.P:ℝ)^5

theorem Scales.short_one (s : Scales) : 1 ≤ s.short := by
  unfold short
  linarith only [one_le_pow₀ (n:=5) s.P1]

/-- Auxiliary passages may use one extra letter from a larger ball. -/
theorem Scales.short_le_six (s : Scales) : s.short ≤ (s.P:ℝ)^6 := by
  rw [short,pow_succ' (s.P:ℝ) 5]
  exact mul_le_mul_of_nonneg_right (by linarith only [s.P_large]) (pow_nonneg s.Pp.le 5)

structure Frame (s : Scales) where
  Q : Type
  [group : Group Q]
  [finite : Fintype Q]
  [nt : Nontrivial Q]
  view : View s.a.G Q
  reduced : view.Reduced s.B
  gen : Controlled (view.balls (wordBalls s.a.A)) ((s.P:ℝ)^6) ⊤

attribute [instance] Frame.group Frame.finite Frame.nt

namespace Frame
variable {s : Scales} (f : Frame s)

abbrev H := f.view.H
abbrev D := residual s.B f.H
abbrev I := f.view.I
abbrev V := f.view.balls (wordBalls s.a.A)

theorem order : Nat.card f.Q ≤ Nat.card s.a.G :=
  (Nat.card_le_card_of_surjective _ f.view.onto).trans f.H.card_le_card_group

theorem volume : log (Nat.card f.Q : ℝ) ≤ s.a.X := s.a.section_le f.order Nat.card_pos

def start (s : Scales) : Frame s where
  Q := s.a.G
  view := View.original _
  reduced := s.original_reduced
  gen := by
    refine ⟨s.a.A,s.a.good.generates,?_⟩
    intro x hx
    exact (View.mem_balls _).mpr ⟨⟨x,trivial⟩,subset_ball (one_le_pow₀ s.P1) hx,rfl⟩

def U : Subgroup f.H :=
  closure (((wordBalls s.a.A).restrict f.H).sets ((s.P:ℝ)^6) : Set f.H)

theorem full : f.U.map f.view.q = ⊤ := by
  obtain ⟨A,g,h⟩ := f.gen
  refine top_unique (g.ge.trans ?_)
  rw [U,MonoidHom.map_closure]
  apply Subgroup.closure_mono
  intro x hx
  obtain ⟨y,hy,e⟩ := f.view.mem_balls.mp (h hx)
  exact ⟨y,(BallSystem.mem_restrict _).mpr hy,e⟩

theorem recovered : residual s.B (f.U.map f.H.subtype) = f.D :=
  f.reduced.lifts f.full

theorem pass {T : Type} [Group T] {b : View s.a.G T} {L : Subgroup f.Q}
    (p : View.Passage s.B f.view b L) (sub : Controlled f.V ((s.P:ℝ)^6) L) :
    Controlled (b.balls (wordBalls s.a.A)) ((s.P:ℝ)^6) ⊤ := by
  obtain ⟨A,hA,inc⟩ := sub
  let C := L.subtype ⁻¹' A
  have gen : closure C = ⊤ := by
    apply (Subgroup.map_injective L.subtype_injective)
    rw [MonoidHom.map_closure,Subgroup.map_top,range_subtype]
    have e : L.subtype '' C = A := Set.image_preimage_eq_of_subset (by
      rw [← MonoidHom.coe_range,range_subtype]
      exact hA ▸ subset_closure)
    rw [e,hA]
  refine ⟨p.ρ '' C,by rw [← MonoidHom.map_closure,gen,map_top_of_surjective _ p.onto],?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact p.short (inc hx)

end Frame
end BabaiDiameter.LogLog
