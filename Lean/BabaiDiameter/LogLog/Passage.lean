import BabaiDiameter.LogLog.Reduced
import BabaiDiameter.LogLog.ViewTransfer

/-! Full inverse images and the projection between successive quotients. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.View
open Subgroup Function
open scoped Classical
variable {G Q T : Type*} [Group G] [Group Q] [Group T]
  {a : View G Q} {b : View G T} {B : ℝ} {L : Subgroup Q}

structure Passage (B : ℝ) (a : View G Q) (b : View G T) (L : Subgroup Q) : Prop where
  before : a.Reduced B
  after : b.Reduced B
  sub : b.H ≤ a.H
  full : ∀ g : a.H, a.q g ∈ L ↔ g.val ∈ b.H

def inverse (a : View G Q) (L : Subgroup Q) := (L.comap a.q).map a.H.subtype

theorem mem_inverse (a : View G Q) (L : Subgroup Q) (h : a.H) :
    h.val ∈ a.inverse L ↔ a.q h ∈ L := by
  constructor
  · rintro ⟨x,m,e⟩
    rwa [← a.H.subtype_injective (show a.H.subtype x = a.H.subtype h from e)]
  · exact fun m => ⟨h,m,rfl⟩

theorem passage [Finite G] (h : a.Reduced B) (L : Subgroup Q) :
    Passage B a (canonical (a.inverse L) B) L :=
  ⟨h,reduced_canonical ..,map_subtype_le _,fun g => (a.mem_inverse L g).symm⟩

namespace Passage
variable (p : Passage B a b L)
include p

theorem contains : a.N ≤ b.H := by
  rintro _ ⟨g,hg,rfl⟩
  exact (p.full g).mp (by rw [MonoidHom.mem_ker.mp hg]; exact one_mem _)

theorem kernel [Finite G] : a.N ≤ b.N := p.before.kernel_mono p.after p.sub p.contains

def prior : b.H →* L := (a.q.comp (inclusion p.sub)).codRestrict L
  (fun x => (p.full _).mpr x.property)

theorem prior_val (h : b.H) : (p.prior h : Q) = a.q (inclusion p.sub h) := rfl

theorem prior_onto : Surjective p.prior := by
  rintro ⟨x,hx⟩
  obtain ⟨g,rfl⟩ := a.onto x
  exact ⟨⟨g.val,(p.full g).mp hx⟩,rfl⟩

theorem prior_ker [Finite G] : p.prior.ker ≤ b.q.ker := by
  intro x hx
  have e := congrArg L.subtype (MonoidHom.mem_ker.mp hx)
  exact b.zero_of_mem.mp (p.kernel (a.zero_of_mem (g:=inclusion p.sub x) |>.mpr e))

variable [Finite G]

def ρ : L →* T := p.prior.liftOfSurjective p.prior_onto ⟨b.q,p.prior_ker⟩

theorem lift (h : b.H) : p.ρ (p.prior h) = b.q h := by
  simp only [ρ,MonoidHom.liftOfSurjective,MonoidHom.liftOfRightInverse_comp_apply]

theorem onto : Surjective p.ρ := by
  intro t
  obtain ⟨h,rfl⟩ := b.onto t
  exact ⟨_,p.lift h⟩

variable [Finite Q]

theorem ker_eq :
    p.ρ.ker = Subgroup.centralizer (residual B (⊤ : Subgroup L) : Set L) := by
  ext x
  obtain ⟨g,rfl⟩ := p.prior_onto x
  rw [MonoidHom.mem_ker,p.lift,← MonoidHom.mem_ker,p.after,
      ← residual_image B p.prior p.prior_onto]
  constructor
  · intro m
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← map_mul,← map_mul,mem_centralizer_iff.mp m y hy]
  · exact fun h => centralizer_pull p.prior (p.prior_ker.trans p.after.le)
      (deep_residual B _).perfect le_rfl
      (by rw [normalizer_eq_top_iff.mpr inferInstance]; trivial) h

theorem small_ker : Small B p.ρ.ker := small_centralizer le_top p.ker_eq.le

theorem image :
    (residual B (⊤ : Subgroup b.H)).map (a.q.comp (inclusion p.sub)) = residual B L := by
  have eq : a.q.comp (inclusion p.sub) = L.subtype.comp p.prior := rfl
  rw [eq,← Subgroup.map_map,residual_image B p.prior p.prior_onto,residual_subtype]

omit [Finite Q] in
theorem short {V : BallSystem G} [Fintype G] {r : ℝ} {x : L}
    (h : x.val ∈ (a.balls V).sets r) : p.ρ x ∈ (b.balls V).sets r := by
  obtain ⟨g,hg,e⟩ := a.mem_balls.mp h
  let g' : b.H := ⟨g.val,(p.full g).mp (e.symm ▸ x.property)⟩
  have eq : p.prior g' = x := Subtype.ext e
  exact b.mem_balls.mpr ⟨g',hg,(p.lift g').symm.trans (congrArg p.ρ eq)⟩

end Passage
end BabaiDiameter.LogLog.View
