import BabaiDiameter.Coordinates.Shift
import BabaiDiameter.Coordinates.Fill

/-! A short word that acts trivially at one coordinate but changes another. -/
set_option autoImplicit false
namespace BabaiDiameter.Coordinates
open Subgroup Finset
open Real (log log_le_log log_nonneg log_pow)
open scoped commutatorElement
variable {G H P ι : Type*} [Group G] [Group H] [Group P]
  {q : H →* MulAut P} {f : P →* G} {a b : H} {x y : G} {v u : P}
  {V : BallSystem H} {s t r X : ℝ}

variable {T : ι → Type*} [∀ i, Group (T i)] {i j : ι}
  {δ : H →* MulAut (∀ i, T i)} {w : ∀ i, T i}
variable [Finite ι] [∀ i, Finite (T i)]

variable (gen : Subgroup.closure ((base V δ).sets s : Set (∀ i, T i)) = ⊤)
    (sn : 0 ≤ s) (tn : 0 ≤ t) (na : ¬ IsMulCommutative (T i)) (ne : i ≠ j)
    (all : ∀ x, x ∈ (point V δ j).sets t)
include gen sn tn na ne all

theorem distinguish :
    ∃ a ∈ V.sets (s+2*t), Inner δ (Pi.evalMonoidHom T j) a 1 ∧
      ∃ w, δ a w i ≠ w i := by
  classical
  choose b m p using fun x => at_point.mp (all x)
  let F := fun z (w : ∀ i, T i) => δ (b z) w i
  have f : Function.Surjective (F 1) :=
    (onto T i).comp (δ (b 1)).surjective
  obtain ⟨v,hv,z,w,e⟩ := obstruction F gen f ne na
  obtain ⟨a,c,q⟩ := mem.mp hv
  have h := V.mul (by positivity) tn (V.mul sn tn c (m z)) (V.inv (m (v j*z)))
  have r := ((q.project (Pi.evalMonoidHom T j)).mul (p z)).mul (p (v j*z)).inv
  change Inner δ _ _ (v j * z * (v j*z)⁻¹) at r
  rw [mul_inv_cancel] at r
  refine ⟨_,V.mono (by linarith : s+t+t ≤ s+2*t) h,r,δ (b (v j*z)) w,fun u => e ?_⟩
  rw [map_mul,map_mul,MulAut.mul_apply,← MulAut.mul_apply _ (δ ((b (v j*z))⁻¹)),
    ← map_mul δ ((b (v j*z))⁻¹) (b (v j*z)),inv_mul_cancel,map_one,MulAut.one_apply,MulAut.mul_apply,inner_id.mp q,
    MulAut.conj_apply,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply] at u
  exact u.symm

theorem witness :
    ∃ v ∈ (base V δ).sets (4*s+4*t), v i ≠ 1 ∧ v j = 1 := by
  obtain ⟨a,m,p,x,n⟩ := distinguish gen sn tn na ne all
  have some : ∃ u ∈ (base V δ).sets s, δ a u i ≠ u i := by
    by_contra! h
    have e : (Pi.evalMonoidHom T i).comp (δ a).toMonoidHom = Pi.evalMonoidHom T i :=
      MonoidHom.eq_of_eqOn_dense gen (fun u k => h u k)
    exact n (DFunLike.congr_fun e x)
  obtain ⟨v,r,u⟩ := some
  have b := bracket m r (by positivity) sn
  refine ⟨_,(base V δ).mono (by linarith : 2*(s+2*t)+2*s ≤ 4*s+4*t) b,?_,?_⟩
  · exact fun e => u (mul_inv_eq_one.mp e)
  · rw [Pi.mul_apply,Pi.inv_apply,p.eval,one_mul,inv_one,mul_one,mul_inv_cancel]

end BabaiDiameter.Coordinates
