import BabaiDiameter.Observe.Unique
import BabaiDiameter.Observe.Telescope

/-! Vertex observations and the two terminal flag tests on an edge. -/
set_option autoImplicit false
namespace BabaiDiameter.Observe
open Incidence Incidence.Port Mixing Module Submodule Natural Flags
variable {b : ℕ} {H G K V : Type*} [Group H] [Group G] [Field K] [AddCommGroup V] [Module K V]

def labels (Y : Edge b → H) (v : Vertex b) (i : Port) : H := Y (edge v i)

def record (p : H →* G) (g : FieldAt b H) (Y : Edge b → H) (v : Vertex b) : G :=
  p (product (labels Y v) (g v))

def columns (ρ : H →* (V ≃ₗ[K] V)) (Y : Edge b → H) : FieldAt b (Submodule K V) :=
  fun v i => col ρ (labels Y v i)

def rows (ρ : H →* (V ≃ₗ[K] V)) (Y : Edge b → H) : FieldAt b (Submodule K (Dual K V)) :=
  fun v i => row ρ (labels Y v i)

def prefixes (Y : Edge b → H) (g : FieldAt b H) : FieldAt b H :=
  fun v => front (labels Y v) (g v)

def suffixes (Y : Edge b → H) (g : FieldAt b H) : FieldAt b H :=
  fun v => rear (labels Y v) (g v)

def testL (ρ : H →* (V ≃ₗ[K] V)) (g : FieldAt b H) (Y : Edge b → H) (j : ℕ) (e : Edge b) :=
  flag ρ (columns ρ Y) (prefixes Y g) b (source e) e.2 j

def testR (ρ : H →* (V ≃ₗ[K] V)) (g : FieldAt b H) (Y : Edge b → H) (j : ℕ) (e : Edge b) :=
  flag (dual ρ) (rows ρ Y) (suffixes Y g) b (source e) e.2 j

def Mark (ρ : H →* (V ≃ₗ[K] V)) (g : FieldAt b H) (Y : Edge b → H) (j : ℕ) (e : Edge b) : Prop :=
  testL ρ g Y j e ≠ ⊥ ∨ testR ρ g Y j e ≠ ⊥

variable [FiniteDimensional K V] {ρ : H →* (V ≃ₗ[K] V)} {p : H →* G}
  {g : FieldAt b H} {Y Z : Edge b → H}

theorem equation (irr : OrbitSize.Irreducible ρ) (inj : Function.Injective ρ)
    (center : p.ker ≤ Subgroup.center H) (pos : 0 < (finrank K V:ℝ))
    (sy : ∀ e, Tiny ρ (Y e)) (sz : ∀ e, Tiny ρ (Z e)) (eq : record p g Y = record p g Z) :
    Balance ρ (prefixes Y g) (suffixes Z g) (fun e => diff ρ (Y e) (Z e)) :=
  fun v => telescope ρ (labels Y v) (labels Z v) (g v)
    (unique irr inj center pos (fun i => sy (edge v i)) (fun i => sz (edge v i)) (congrFun eq v))


end BabaiDiameter.Observe
