/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:49:07 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurCanonical
public import CatLib.FusionRing.Analysis.ConvolutionEquiv

/-! # Frobenius models of canonical fusion bialgebras

To identify a model it suffices to compute convolution in the
coordinates of the endomorphism algebra and verify that the unit
is isometric. The resulting identification preserves both traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
  {A : C} {I J : Type*}

/-- Change the index type without changing the underlying algebra. -/
def Coordinates.relabel (E : Coordinates I A) (e : I ≃ J) : Coordinates J A where
  eval := LinearEquiv.trans {
    toFun := fun x => x ∘ e
    invFun := fun x => x ∘ e.symm
    left_inv := by intro x; ext1 j; exact congrArg x (e.apply_symm_apply j)
    right_inv := by intro x; ext1 i; exact congrArg x (e.symm_apply_apply i)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } E.eval
  mul := fun x y => E.mul (x ∘ e) (y ∘ e)
  map_star := fun x => E.map_star (x ∘ e)

theorem Coordinates.eval_relabel (E : Coordinates I A) (e : I ≃ J) (f : J → ℂ) :
    (E.relabel e).eval f = E.eval (f ∘ e) := rfl

theorem Coordinates.symm_relabel (E : Coordinates I A) (e : I ≃ J) (f : A ⟶ A) (i : I) :
    (E.relabel e).eval.symm f (e i) = E.eval.symm f i :=
  congrArg (E.eval.symm f) (e.symm_apply_apply i)

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [UnitaryMonoidalCategory C] [MonObj A] [Fintype I] {B : Type*}
  [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
  (E : Coordinates I A) (s : ScalarUnit C) (frob : IsBimoduleComultiplication (dagger μ[A]))
  (P : FusionBialgebra I B)

/-- On the function side the star algebra identification is `E`.
On the other side it is the equivalence `comparison`. -/
structure Model where
  comparison : B ≃⋆ₐ[ℂ] Dual frob
  transform (x : I → ℂ) : comparison (P.fourier x) = fourier frob (E.eval x)
  integral (x : I → ℂ) : P.integral x = haar s A (E.eval x)
  trace (x : B) : P.trace x = dualTrace s frob (comparison x)

def modelOfConvolution (u : η[A] ≫ dagger η[A] = 𝟙 (𝟙_ C))
    (h : ∀ x y, P.convolution x y = E.eval.symm (convolution (E.eval x) (E.eval y))) :
    Model E s frob P := by
  have n : η[A] ≠ 0 := fun z => id_unit s (by rw [← u,z,zero_comp])
  let Q := (E.pair s frob n).canonical
  have r : Realizes E s frob Q := E.realizes s frob n u
  have c : P.convolution = Q.convolution := by
    funext x y
    apply Q.fourier.injective
    rw [Q.fourier_convolution,r.1,r.1,r.1,h,LinearEquiv.apply_symm_apply]
    rfl
  refine {
    comparison := FusionBialgebra.convolutionEquiv c
    transform := fun x => (FusionBialgebra.convolutionEquiv_fourier c x).trans (r.1 x)
    integral := fun x => (DFunLike.congr_fun (FusionBialgebra.integral_eq_of_convolution c) x).trans
      (r.2.1 x)
    trace := ?_ }
  intro x
  rw [← FusionBialgebra.convolutionEquiv_trace c x]
  exact r.2.2 ((fourier frob).symm _)

end CatLib.QuantumSchur
