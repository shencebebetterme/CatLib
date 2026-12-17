/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:32:29 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedCoalgebra
public import CatLib.TensorCategory.Tannaka.MixedCoefficients

/-! # The mixed matrix coefficients of a represented fiber functor

For the representing object `P` of `F`, these live in the convolution dual
of `G(P)`. The universal vector makes every linear form on `G(P)` a single
matrix coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.Representative
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Module WithConv FiniteDual
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] {F : C ⥤ ModuleCat.{w} k} [F.Monoidal]
  (G : C ⥤ ModuleCat.{w} k) [G.Monoidal] [G.Linear k] [G.Additive] (r : Representative F)

/-- The matrix coefficient as a functional on the mixed coalgebra. -/
def coefficient (X : C) : F.obj X →ₗ[k] Dual k (G.obj X) →ₗ[k] WithConv (Dual k (G.obj r.P)) where
  toFun x := {
    toFun := fun φ => toConv (φ.comp (G.map ((r.e X).symm x)).hom)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro φ
    apply WithConv.ext
    apply LinearMap.ext
    intro v
    change φ ((G.map ((r.e X).symm (x+y))).hom v) =
      φ ((G.map ((r.e X).symm x)).hom v) + φ ((G.map ((r.e X).symm y)).hom v)
    rw [map_add, G.map_add, ← map_add]
    rfl
  map_smul' b x := by
    apply LinearMap.ext
    intro φ
    apply WithConv.ext
    apply LinearMap.ext
    intro v
    change φ ((G.map ((r.e X).symm (b • x))).hom v) = b • φ ((G.map ((r.e X).symm x)).hom v)
    rw [map_smul, G.map_smul, ← map_smul]
    rfl

omit [MonoidalCategory C] [F.Monoidal] [G.Monoidal] in
theorem coefficient_apply {X : C} (x : F.obj X) (φ : Dual k (G.obj X)) (v : G.obj r.P) :
    (r.coefficient G X x φ).ofConv v = φ (((r.transform G v).app X).hom x) := rfl

theorem coefficient_mul {X Y : C} (x : F.obj X) (y : F.obj Y)
    (φ : Dual k (G.obj X)) (ψ : Dual k (G.obj Y)) :
    letI := r.mixedCoalgebra G
    r.coefficient G X x φ * r.coefficient G Y y ψ =
      r.coefficient G (X ⊗ Y) ((μ F X Y).hom (x ⊗ₜ[k] y)) (copair (F := G) φ ψ) := by
  let := r.mixedCoalgebra G
  apply WithConv.ext
  apply LinearMap.ext
  intro v
  rw [pair_mul, coefficient_apply, copair, LinearMap.comp_apply]
  refine Eq.trans ?_ (congrArg (pair φ ψ) (r.tensor_transform G v x y).symm)
  induction Coalgebra.comul (R := k) v using TensorProduct.inductionOn with
  | tmul s t => rfl
  | add u w hu hw => simp only [map_add, hu, hw]

/-- The mixed coefficient system realized on the dual of `G(P)`. -/
def coefficients :
    letI := r.mixedCoalgebra G
    MixedCoefficients F G (WithConv (Dual k (G.obj r.P))) := by
  let := r.mixedCoalgebra G
  refine { coeff := r.coefficient G
           natural := ?_
           mul := r.coefficient_mul G
           induction := ?_ }
  · intro X Y f x φ
    apply WithConv.ext
    apply LinearMap.ext
    intro v
    rw [coefficient_apply, coefficient_apply, LinearMap.comp_apply]
    exact congrArg φ (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((r.transform G v).naturality f)) x)
  · intro P one _ a
    have e : r.coefficient G r.P r.point a.ofConv = a := by
      apply WithConv.ext
      apply LinearMap.ext
      intro v
      rw [coefficient_apply, transform_apply, point, LinearEquiv.symm_apply_apply, G.map_id]
      rfl
    exact e ▸ one r.P r.point a.ofConv

end CatLib.Tannaka.Representative
