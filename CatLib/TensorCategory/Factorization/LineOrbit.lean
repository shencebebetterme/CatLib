/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:03:27 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.FromFactorization
public import CatLib.TensorCategory.Factorization.CoverEquivalence
public import CatLib.CategoryTheory.Abelian.DeligneProjectiveCovers
public import CatLib.TensorCategory.Module.FiberVec

/-! # The first factor acts regularly on the module induced from a fiber functor -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A B C W : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Monoidal] [j.Additive] [IsTensorFunctor k j]

open FiniteFiberFunctor
variable (P : FiniteFiberFunctor k C)

/-- An exact linear functor agreeing objectwise with tensoring by the
line in a Deligne product with vector spaces is an equivalence. -/
theorem line_equivalence (T : DeligneTensorProduct.{u,u+1} k A P.Vec W)
    (F : A ⥤ W) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (h : ∀ X, Nonempty (F.obj X ≅ T.tensor.obj.obj (X,Vec.line P))) : F.IsEquivalence := by
  let R : SimpleProjectiveCovers P.Vec := {
    obj := fun x => x.rep
    π := fun x => 𝟙 x.rep
    isCover := fun x => ⟨FiniteVectorSpaces.projective k _,inferInstance,
      fun q _ eq => ⟨q,eq,Category.comp_id _⟩⟩ }
  let L := SimpleProjectiveCovers.choose k A
  let Q := SimpleProjectiveCovers.choose k W
  let e := (Equiv.prodUnique (SimpleClass A) (SimpleClass P.Vec)).symm.trans T.exteriorSimpleEquiv
  let v : Vec.line P ≅ (default : SimpleClass P.Vec).rep :=
    (SimpleClass.repOfIso _).symm
  have w (X : A) := (h X).some ≪≫ T.tensor.obj.mapIso ((Iso.refl X).prod v)
  apply L.equivalence_of_matching k Q F e
  · intro x
    exact ⟨w x.rep ≪≫ (T.exteriorSimpleRepIso (x,default)).symm⟩
  · intro x
    exact ⟨w (L.obj x) ≪≫ (T.exteriorProjectiveCoverIso L R Q (x,default)).symm⟩

variable [MonoidalLeftAction B W] [LinearModuleCategory B W k]

theorem line_orbit (i : A ⥤ B) [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{u,u+1} k A P.Vec W)
    (h : ∀ X x, Nonempty (i.obj X ⊙ₗ (slice T).obj x ≅ T.tensor.obj.obj (X,x))) :
    letI := RestrictAction.action i W
    Nonempty (ModuleEquivalence A A W) := by
  let := RestrictAction.action i W
  let := RestrictAction.linearOfTensorFunctor i W k
  let m := (slice T).obj (Vec.line P)
  let := Functor.additive_of_preserves_binary_products (actionRight A m)
  let := line_equivalence P T (actionRight A m) fun X => h X (Vec.line P)
  exact ⟨{ toModuleFunctor := actionRightModuleFunctor m
           isEquivalence := inferInstanceAs (actionRight A m).IsEquivalence }⟩

end CatLib.FiniteFactorization
