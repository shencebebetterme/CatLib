/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:25:39 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.AffineComparison
public import CatLib.HopfAlgebra.Super.TensorRepresentation

/-! # Tensorators of the supergroup comparison -/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Tannaka
open finiteRational WithConv
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k : Type u} [Field k] [NeZero (2 : k)]
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [Linear k C] [BraidedCategory C]
    [RightRigidCategory C] {F : C ⥤ ModuleCat.{u} k} [F.Monoidal]
    {z : TensorAut F} (h : IsSuperFiberFunctor F z)
    [F.Additive] [∀ X, FiniteDimensional k (F.obj X)] [HasCoend (bifunctor F)]

local notation "Q" => Coend F
local notation "Z" => parityCharacter h.square

omit [NeZero (2 : k)] in
/-- Left translation on coefficients is cancelled by parity on vectors. -/
theorem coact_left (X : C) (x : F.obj X) :
    TensorProduct.map (z.asIso.hom.hom.app X).hom (Z).left.toLinearMap (coact F X x) =
      coact F X x := by
  let b : CategoryTheory.End F := CategoryTheory.End.of z.asIso.hom.hom
  have sq : b * b = 1 :=
    congrArg (fun u : TensorAut F => CategoryTheory.End.of u.asIso.hom.hom) h.square
  apply contract_ext
  intro l
  obtain ⟨a,rfl⟩ := (endEquivDual F).surjective l
  have e (u : F.obj X ⊗[k] Q) :
      contract (F.obj X) (evaluate F a)
        (TensorProduct.map (z.asIso.hom.hom.app X).hom (Z).left.toLinearMap u) =
      (b.asHom.app X).hom (contract (F.obj X) (evaluate F (b*a)) u) := by
    induction u using TensorProduct.inductionOn with
    | add u v i j => simp only [map_add,i,j]
    | tmul y c =>
      have w := (Z).dual_left (toConv (evaluate F a)) c
      change evaluate F a ((Z).left.toLinearMap c) =
        (toConv (evaluate F b) * toConv (evaluate F a)).ofConv c at w
      rw [evaluate_product,ofConv_toConv] at w
      rw [TensorProduct.map_tmul,contract_tmul,w,contract_tmul,map_smul]
      rfl
  change contract (F.obj X) (evaluate F a) _ = contract (F.obj X) (evaluate F a) _
  rw [e,contract_evaluate,contract_evaluate]
  change ((b*(b*a)).asHom.app X).hom x = _
  rw [← mul_assoc,sq,one_mul]

/-- The original tensorator intertwines the signed tensor coaction with
the canonical coaction on the tensor product. -/
theorem coact_super_tensor (X Y : C) (x : F.obj X) (y : F.obj Y) :
    (μ F X Y).hom.rTensor Q
      ((supergroup h).combine (z.asIso.hom.hom.app Y).hom (coact F X x) (coact F Y y)) =
      coact F (X ⊗ Y) ((μ F X Y).hom (x ⊗ₜ[k] y)) := by
  rw [← coact_tensor F X Y x y]
  exact congrArg ((μ F X Y).hom.rTensor Q) ((Z).combine_eq _ _ _ (coact_left h Y y))

end CatLib.MatrixCoefficient
