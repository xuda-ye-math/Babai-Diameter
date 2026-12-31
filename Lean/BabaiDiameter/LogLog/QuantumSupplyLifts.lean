import BabaiDiameter.LogLog.QuantumSupplyWord
import BabaiDiameter.LogLog.QuantumQuotientModel

/-! Representatives of the labels and conjugators in the original
group. All eight letters meet the radius in the transfer estimate. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker
open scoped Classical commutatorElement

namespace Supply

variable {s : Scales} {f : Frame s} {V : BallSystem f.Q} {k : ℕ}

structure Labels (f : Frame s) (V : BallSystem f.Q) (k : ℕ) where
  x : Fin k → f.H
  y : Fin k → f.H
  hx : ∀ i, (x i).val ∈ s.original.sets ((s.P:ℝ)^100)
  hy : ∀ j, (y j).val ∈ s.original.sets ((s.P:ℝ)^100)
  qx : ∀ i, f.view.q (x i) ∈ V.sets (1/10)
  qy : ∀ j, f.view.q (y j) ∈ V.sets (1/10)
  distinct : ∀ a b, a ≠ b → Function.Injective
    (fun j => value (f.view.q ∘ x) a b (f.view.q (y j)))

theorem lift_family (short : V.sets 2 ⊆ f.V.sets ((s.P:ℝ)^100))
    {x : Fin k → f.Q} (hx : ∀ i, x i ∈ V.sets (1/10)) :
    ∃ b : Fin k → f.H, (∀ i, (b i).val ∈ s.original.sets ((s.P:ℝ)^100)) ∧
      (∀ i, f.view.q (b i) = x i) := by
  have lift (i : Fin k) := f.view.mem_balls.mp (short (V.mono (by norm_num) (hx i)))
  choose b hb eq using lift
  exact ⟨b,hb,eq⟩

theorem labels (short : V.sets 2 ⊆ f.V.sets ((s.P:ℝ)^100))
    {x : Fin k → f.Q} (d : Pool V x) :
    ∃ z : Labels f V k, ∀ i, f.view.q (z.x i) = x i := by
  obtain ⟨y,hy,inj⟩ := d.conjugators k le_rfl
  obtain ⟨a,ha,qa⟩ := lift_family short d.short
  obtain ⟨b,hb,qb⟩ := lift_family short hy
  have hx' (i) : f.view.q (a i) ∈ V.sets (1/10) := by rw [qa]; exact d.short i
  have hy' (i) : f.view.q (b i) ∈ V.sets (1/10) := by rw [qb]; exact hy i
  refine ⟨⟨a,b,ha,hb,hx',hy',?_⟩,qa⟩
  have eq : f.view.q ∘ a = x := funext qa
  rw [eq]
  simpa only [qb] using inj

namespace Labels

variable (z : Labels f V k)

theorem nontrivial {a b e j : Fin k} (ab : a ≠ b) (ej : e ≠ j) :
    f.view.q (word z.x z.y a b e j).prod ≠ 1 := by
  rw [image,Ne,inv_mul_eq_one]
  exact fun h => ej (z.distinct _ _ ab h)

theorem inside (a b e j : Fin k) :
    f.view.q (word z.x z.y a b e j).prod ∈ V.sets 2 :=
  image_short _ z.qx z.qy _ _ _ _

theorem short (a b e j : Fin k) :
    ∀ u ∈ word z.x z.y a b e j, u.val ∈ s.original.sets ((s.P:ℝ)^1000) := by
  have sub := s.original.mono (pow_le_pow_right₀ s.P1 (by decide : (100:ℕ) ≤ 1000))
  exact letters (S:=fun u : f.H => u.val ∈ s.original.sets ((s.P:ℝ)^1000))
    (fun _ h => s.original.inv h) (fun i => sub (z.hx i)) (fun i => sub (z.hy i)) _ _ _ _

theorem length_le (a b e j : Fin k) :
    ((word z.x z.y a b e j).length:ℝ) ≤ (s.P:ℝ)^1000 := by
  rw [length]
  apply le_trans _ (le_self_pow₀ s.P1 (by decide))
  exact (by norm_num : ((8:ℕ):ℝ) ≤ 10^10).trans s.P_large

theorem matrix {I : Type} [Fintype I] [DecidableEq I] {M : s.a.G → Matrix I I ℂ}
    (model : LocalModel (s.original.sets ((s.P:ℝ)^(10^7:ℕ))) (1/(s.P:ℝ)^(10^7:ℕ)) M)
    (a b e j : Fin k) :
    ((word z.x z.y a b e j).map fun u => sharp (M u.val)).prod =
      (W (M ∘ (fun i => (z.x i).val)) (M ∘ (fun i => (z.y i).val)) e b a)ᴴ *
        W (M ∘ (fun i => (z.x i).val)) (M ∘ (fun i => (z.y i).val)) j b a := by
  have sub := s.original.mono (pow_le_pow_right₀ s.P1 (by decide : (100:ℕ) ≤ 10^7))
  exact word_matrix (x:=z.x) (y:=z.y) (fun u : f.H => M u.val)
    (fun i => model.adjoint _ (sub (z.hx i))) (fun i => model.adjoint _ (sub (z.hy i)))
    (fun i => model.unitary _ (sub (z.hy i))) _ _ _ _

end Labels
end Supply
end BabaiDiameter.LogLog.Quantum
