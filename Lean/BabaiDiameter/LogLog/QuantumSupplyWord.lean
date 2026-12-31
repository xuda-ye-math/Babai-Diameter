import BabaiDiameter.LogLog.QuantumSupplyPool
import BabaiDiameter.LogLog.QuantumOrderedLabels

/-! The two four-letter products occur in opposite orders. Their
quotient image is the difference of two conjugates of the same element. -/
set_option autoImplicit false
noncomputable section
namespace BabaiDiameter.LogLog.Quantum
open Matrix Real
open scoped ComplexOrder MatrixOrder Kronecker
open scoped Classical commutatorElement

namespace Supply

variable {G Q I : Type} [Group G] [Group Q] {k : ℕ} {x y : Fin k → G}

def block (x y : Fin k → G) (e b a : Fin k) : List G :=
  [(y e)⁻¹,(x b)⁻¹,x a,y e]

def word (x y : Fin k → G) (a b e f : Fin k) : List G :=
  block x y e a b ++ block x y f b a

theorem length (x y : Fin k → G) (a b e f : Fin k) : (word x y a b e f).length = 8 := rfl

theorem letters {S : G → Prop} (inv : ∀ z, S z → S z⁻¹)
    (hx : ∀ i, S (x i)) (hy : ∀ j, S (y j)) (a b e f : Fin k) :
    ∀ z ∈ word x y a b e f, S z := by
  simp only [word,block,List.cons_append,List.nil_append,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨inv _ (hy e),inv _ (hx a),hx b,hy e,inv _ (hy f),inv _ (hx b),hx a,hy f⟩

theorem image (q : G →* Q) (x y : Fin k → G) (a b e f : Fin k) :
    q (word x y a b e f).prod =
      (value (q ∘ x) a b (q (y e)))⁻¹ * value (q ∘ x) a b (q (y f)) := by
  simp only [word,block,List.prod_append,List.prod_cons,List.prod_nil,mul_one,map_mul,map_inv,
    value,Function.comp_apply,_root_.mul_inv_rev,inv_inv,mul_assoc]

theorem image_short {V : BallSystem Q} (q : G →* Q)
    (hx : ∀ i, q (x i) ∈ V.sets (1/10)) (hy : ∀ j, q (y j) ∈ V.sets (1/10))
    (a b e f : Fin k) : q (word x y a b e f).prod ∈ V.sets 2 := by
  rw [MonoidHom.map_list_prod]
  have h : ∀ u ∈ (word x y a b e f).map q, u ∈ V.sets (1/10) := by
    intro u hu
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
    exact letters (S:=fun z => q z ∈ V.sets (1/10)) (fun z hz => by rw [map_inv]; exact V.inv hz)
      hx hy a b e f g hg
  apply V.mono _ (V.product (by norm_num) _ h)
  rw [List.length_map,length]
  norm_num

variable [Fintype I] [DecidableEq I]

theorem collapse (A B Y : Matrix I I ℂ) (hy : Y ∈ unitaryGroup I ℂ) :
    (Yᴴ * B * Y)ᴴ * (Yᴴ * A * Y) = Yᴴ * (Bᴴ * (A * Y)) := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc Yᴴ,Matrix.mul_assoc Bᴴ,
    Matrix.mul_assoc Yᴴ A Y,← Matrix.mul_assoc Y Yᴴ,
    show Y * Yᴴ = 1 from mem_unitaryGroup_iff.mp hy,Matrix.one_mul]

variable (M : G → Matrix I I ℂ)
  (hx : ∀ i, M (x i)⁻¹ = (M (x i))ᴴ)
  (hy : ∀ j, M (y j)⁻¹ = (M (y j))ᴴ)
  (uy : ∀ j, M (y j) ∈ unitaryGroup I ℂ)

include hx hy uy

theorem block_matrix (e b a : Fin k) :
    ((block x y e b a).map (fun z => sharp (M z))).prod = W (M ∘ x) (M ∘ y) e b a := by
  simp only [block,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Matrix.mul_one,
    hx,hy,W,R,Function.comp_apply]
  conv_rhs => rw [← sharp_adjoint,← sharp_mul,collapse _ _ _ (uy e)]
  simp only [sharp_mul]

theorem word_matrix (a b e f : Fin k) :
    ((word x y a b e f).map (fun z => sharp (M z))).prod =
      (W (M ∘ x) (M ∘ y) e b a)ᴴ * W (M ∘ x) (M ∘ y) f b a := by
  rw [word,List.map_append,List.prod_append,block_matrix M hx hy uy,block_matrix M hx hy uy]
  simp only [W,conjTranspose_mul,conjTranspose_conjTranspose]

end Supply
end BabaiDiameter.LogLog.Quantum
