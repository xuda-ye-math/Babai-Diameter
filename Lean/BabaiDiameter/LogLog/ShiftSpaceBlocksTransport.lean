import BabaiDiameter.LogLog.ShiftSpaceBlocksPhase

/-! Errors for products, inverses and transported phases in the local chart. -/
set_option autoImplicit false
namespace BabaiDiameter.LogLog.BlockShift
open Matrix Blocks Diagonal

variable {I J G : Type} [Group G] [Fintype I] [DecidableEq I]
  {s Y δ ε : ℝ} {V : BallSystem G} {A : G → Matrix I I ℂ}
  {e : I → J} {π : G → Equiv.Perm J} {L : Subgroup G}
  {x y : G} {w v : J → Phase}

theorem mul (h : Chart V s Y A) {m n : ℕ} (hx : Within V s Y m x) (hy : Within V s Y n y)
    (mx : m < 300) (my : n < 300)
    (a : (A x - diag e w).opNorm ≤ δ) (b : (A y - diag e v).opNorm ≤ ε) :
    (A (x * y) - diag e (w + v)).opNorm ≤ tiny Y 1000 + (δ + ε) := by
  rw [diag_add]
  apply (opNorm_sub_le_add_sub _ _ _).trans
  apply add_le_add (h.approx hx hy mx my)
  apply (opNorm_sub_le_add_sub _ (diag e w * A y) _).trans
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, opNorm_mul_unitary _ (h.unit hy my.le),
    opNorm_unitary_mul (diag_unitary e w)]
  exact add_le_add a b

theorem inv (h : Chart V s Y A) {m : ℕ} (hx : Within V s Y m x) (mx : m ≤ 300)
    (a : (A x - diag e w).opNorm ≤ δ) :
    (A x⁻¹ - diag e (-w)).opNorm ≤ δ := by
  rw [h.model.adjoint x (h.mono hx mx), diag_neg, ← conjTranspose_sub, opNorm_conjTranspose]
  exact a

theorem conj_length (h : Chart V s Y A) (hx : Within V s Y 1 x) (hy : Within V s Y 0 y) :
    Within V s Y 2 (x⁻¹ * y * x) := by
  have t := h.conj (x := x⁻¹) (V.inv hx : Within V s Y 1 x⁻¹) hy (l := 2) (by decide) (by decide)
  rwa [inv_inv] at t

theorem transported (h : Action V s Y L A e π)
    (hx : Within V s Y 1 x) (hy : Within V s Y 0 y)
    (a : (A y - diag e w).opNorm ≤ tiny Y 180) :
    (A (x⁻¹ * y * x) - diag e (w ∘ π x)).opNorm ≤ tiny Y 80 := by
  have t := h.toChart
  have u := t.unit hx (by decide)
  have l := t.approx hx (conj_length t hx hy) (by decide) (by decide)
  rw [show x * (x⁻¹ * y * x) = y * x by group, opNorm_sub_comm] at l
  have r := t.approx hy hx (by decide) (by decide)
  have p : (A y * A x - diag e w * A x).opNorm ≤ tiny Y 180 := by
    rw [← Matrix.sub_mul, opNorm_mul_unitary _ u]
    exact a
  have q := intertwine t (h.pattern x (t.mono hx (by decide))) w
  have a₁ := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add l r)
  have a₂ := (opNorm_sub_le_add_sub _ _ _).trans (add_le_add p q)
  rw [← opNorm_unitary_mul u, Matrix.mul_sub]
  apply (opNorm_sub_le_add_sub _ _ _).trans
  exact Diagonal.budget t.one t.two
    (a₁.trans (Diagonal.budget t.one t.two (tiny_le t.one (by decide)) (tiny_le t.one (by decide))))
    (a₂.trans (Diagonal.budget t.one t.two (tiny_le t.one (by decide)) (tiny_le t.one (by decide))))

theorem difference (h : Action V s Y L A e π)
    (hx : Within V s Y 1 x) (hy : Within V s Y 0 y) (ly : y ∈ L) :
    Within V s Y 3 (x⁻¹ * y * x * y⁻¹) ∧
    ∃ w : J → Phase,
      (A (x⁻¹ * y * x * y⁻¹) - diag e (w ∘ π x + -w)).opNorm ≤ tiny Y 50 := by
  have t := h.toChart
  obtain ⟨w, a⟩ := cellwise (h.scalar y ly (t.mono hy (by decide)))
  have b := transported h hx hy a
  have c := inv t hy (by decide) a
  have hx' := conj_length t hx hy
  have hy' : Within V s Y 0 y⁻¹ := V.inv hy
  refine ⟨t.mul hx' hy' (by decide) (by decide), w,
    (mul t hx' hy' (by decide) (by decide) b c).trans ?_⟩
  exact Diagonal.budget t.one t.two (tiny_le t.one (by decide))
    (Diagonal.budget t.one t.two (tiny_le t.one (by decide)) (tiny_le t.one (by decide)))

end BabaiDiameter.LogLog.BlockShift
