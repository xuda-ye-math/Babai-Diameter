import BabaiDiameter.Recording.Ratio
import BabaiDiameter.Decay.Mark

/-! The small-support count for arbitrary letters of small displacement rank. -/
set_option autoImplicit false
namespace BabaiDiameter.Recording
open Module Real Vtlean.NonVN Natural Mixing Incidence Observe Decay
variable {A H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]
  [Fintype A] [Nonempty A]

variable [FiniteDimensional K V] {p : H →* G} {ρ : H →* (V ≃ₗ[K] V)}
  {B : BallSystem G} {s t : ℝ} {μ : Law H} {y : A → H}

theorem count_letters (irr : OrbitSize.Irreducible ρ) (inj : Function.Injective ρ)
    (center : p.ker ≤ Subgroup.center H) (pos : 0 < (finrank K V:ℝ))
    (sp : Spread ρ μ) (short : Short p B t μ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (small : ∀ a, Tiny ρ (y a)) (inside : ∀ a, p (y a) ∈ B.sets s) (faith : Function.Injective y) :
    log (Fintype.card A) ≤ 3/4*log (B.sets (3*s+6*t)).card + 2 := by
  classical
  let b := depth (finrank K V)
  let j := level (finrank K V)
  let : Fintype (Index b) := Fintype.ofFinite _
  let : Nonempty (Edge b) := ⟨(1,Port.first)⟩
  let Y := fun x : Edge b → A => y ∘ x
  let m := fun g x => Mark ρ g (Y x) j
  obtain ⟨g,hg,low⟩ := select (law b μ) m (fun x i =>
    marked pos sp rfl rfl (Y:=Y x) (fun u => small (x u)) i)
  let D := B.sets (3*s+6*t)
  let : Nonempty D := ⟨⟨1,B.one (by positivity)⟩⟩
  let f := fun (x : Edge b → A) (v : Vertex b) => (⟨record p g (Y x) v,
    short_record ht hs (fun i => inside (x i)) (fun w i => short _ (supported hg w i)) v⟩ : D)
  have recov (x z : Edge b → A) (eq : f x = f z) (e : Edge b)
      (l : ¬ m g x e) (r : ¬ m g z e) : x e = z e := by
    apply faith
    have h : record p g (Y x) = record p g (Y z) :=
      funext fun v => congrArg Subtype.val (congrFun eq v)
    exact recovery irr inj center pos (fun u => small (x u)) (fun u => small (z u)) h
      (j:=j) (by unfold b depth j; omega) e l r
  have eq : 3 * Fintype.card (Vertex b) = 2 * Fintype.card (Edge b) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Port.card]
    ring
  have le := saving eq f (m g) recov low
  simpa only [Fintype.card_coe] using le


end BabaiDiameter.Recording
