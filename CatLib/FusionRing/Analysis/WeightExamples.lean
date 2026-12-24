/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:16:29 +08:00
-/
module

public import CatLib.FusionRing.Analysis.BalancedFourier
public import CatLib.FusionRing.Analysis.FusionSubalgebra
public import CatLib.FusionRing.Analysis.ProjectionTransport

/-! # What the atom masses control

Examples for Liu–Palcoux–Wu, §§5–6. These use precisely the
canonical normalization of Definition 2.13. On the two-point algebra,
a small second mass violates Young's bound, and a large second mass
violates the sum-set estimate. Even at the usual weights the one-norm
need not be multiplicative on signed functions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

theorem univ_support : P.FusionSupport Set.univ :=
  ⟨Set.mem_univ _,fun _ _ => Set.mem_univ _,fun _ _ _ _ _ _ => Set.mem_univ _⟩

theorem unit_support : P.FusionSupport {P.unit} where
  unit := rfl
  dual := by rintro _ rfl; exact P.dual_unit
  product := by
    rintro _ _ k rfl rfl h
    have e := (P.convolution_ne_iff (point_nonneg _) (point_nonneg _) k).mpr
      ⟨_,_,by rw [point_self]; exact one_ne_zero,by rw [point_self]; exact one_ne_zero,h⟩
    rw [P.unit_convolution,point_apply] at e
    simpa using e

namespace TwoPoint

def light : (basis false).Weights where
  value i := if i then 1/2 else 1
  pos i := by cases i <;> norm_num
  dual _ := rfl
  unit := rfl

variable (w : (basis false).Weights)

theorem convolution_square :
    w.bialgebra.convolution (point true) (point true) =
      (w.bialgebra.measure true : ℂ) • point false := by
  apply w.bialgebra.fourier.injective
  rw [w.bialgebra.fourier_convolution,map_smul,measure,w.bialgebra_weight,
    Complex.ofReal_pow,sq]
  change w.fourier _ * w.fourier _ = _ • w.fourier _
  rw [w.point_image,w.point_image,smul_mul_assoc,mul_smul_comm,smul_smul]
  dsimp only
  rw [show w.value false = 1 from w.unit,Complex.ofReal_one,one_smul]
  exact congrArg _ (product false true true)

theorem convolution_size :
    w.bialgebra.size (w.bialgebra.convolution (point true) (point true)) = 1 := by
  rw [convolution_square,size,supportProj_smul (w.bialgebra.measure_ne _),
    supportProj_eq (point_projection _),w.bialgebra.lpNorm_point]
  exact w.bialgebra.measure_unit

theorem small_not_young : ¬ light.bialgebra.Young 1 := by
  intro h
  have e := h 1 1 1 (by simp) (by simp) (by simp) rfl (point true) (point true)
  rw [convolution_square,light.bialgebra.lpNorm_one_smul (light.bialgebra.measure_pos _).le,
    light.bialgebra.lpNorm_point,light.bialgebra.lpNorm_point,
    show light.bialgebra.measure false = 1 from light.bialgebra.measure_unit,
    measure,light.bialgebra_weight] at e
  norm_num [light] at e

theorem large_sum_set :
    examplePair.size (examplePair.convolution (supportProj (point true))
      (supportProj (point true))) < examplePair.size (point true) := by
  rw [supportProj_eq (point_projection _),examplePair,convolution_size,
    size_point,measure,weights.bialgebra_weight]
  norm_num [weights]

theorem large_inverse_sum_set :
    IsStarProjection ((examplePair.size (point true) : ℂ)⁻¹ •
        examplePair.convolution (point true) (point true)) ∧
      examplePair.size (examplePair.convolution (point true) (point true)) ≠
        examplePair.size (point true) := by
  constructor
  · rw [examplePair,convolution_square,size_point,inv_smul_smul₀ (weights.bialgebra.measure_ne _)]
    exact point_projection _
  · simpa only [supportProj_eq (point_projection _)] using large_sum_set.ne

theorem full_not_range :
    ¬ ∃ b, examplePair.Biprojection b ∧ ∀ x, b * x = x := by
  rintro ⟨b,h,e⟩
  have eq : b = 1 := (mul_one b).symm.trans (e 1)
  obtain ⟨c,q,hq,t⟩ := h.image
  rw [eq] at t
  exact no_dual_jones ⟨c,q,hq.isIdempotentElem,t⟩

theorem unique_biprojection {b : Bool → ℂ} (h : examplePair.Biprojection b) : b = point false := by
  have u : b false = 1 := h.unit
  ext1 i
  cases i
  · rw [u,point_self]
  rcases projection_coord h.projection true with e|e
  · simp [point_apply,e]
  have t : b = 1 := by ext1 i; cases i <;> assumption
  exact (full_not_range ⟨_,h,fun x => by rw [t,one_mul]⟩).elim

/-- In this canonical example even the sets of coordinate fusion
subalgebras and nonzero biprojections cannot be in bijection. -/
theorem no_correspondence :
    ¬ Nonempty ({b // examplePair.Biprojection b} ≃ {s // examplePair.FusionSupport s}) := by
  rintro ⟨e⟩
  let a := (⟨_,examplePair.univ_support⟩ : {s // examplePair.FusionSupport s})
  let b := (⟨_,examplePair.unit_support⟩ : {s // examplePair.FusionSupport s})
  have h : a = b := e.symm.injective (Subtype.ext
    ((unique_biprojection (e.symm a).property).trans (unique_biprojection (e.symm b).property).symm))
  have t : true ∈ b.val := h ▸ (show true ∈ a.val from Set.mem_univ _)
  exact Bool.noConfusion (show true = false from t)

theorem signed_cancellation :
    ∃ x y, standard.bialgebra.lpNorm 1 (standard.bialgebra.convolution x y) <
      standard.bialgebra.lpNorm 1 x * standard.bialgebra.lpNorm 1 y := by
  let y := table false true
  have e : standard.bialgebra.convolution 1 y = 0 := by
    apply standard.bialgebra.fourier.injective
    rw [standard.bialgebra.fourier_convolution,map_zero]
    change standard.fourier _ * standard.fourier _ = _
    rw [standard.fourier_eq,standard.fourier_eq]
    ext1 i
    cases i <;> norm_num [Fintype.sum_bool,standard,basis,entries,y]
  refine ⟨1,y,?_⟩
  rw [e,standard.bialgebra.lpNorm_one]
  simp only [Pi.zero_apply,norm_zero,mul_zero,Finset.sum_const_zero]
  exact mul_pos (WeightedLp.lp_pos standard.bialgebra.measure_pos 1 one_ne_zero)
    (WeightedLp.lp_pos standard.bialgebra.measure_pos 1 ((table false).ne_zero true))

end TwoPoint
end CatLib.FusionBialgebra
