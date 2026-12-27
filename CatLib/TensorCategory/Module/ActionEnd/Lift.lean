/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:06:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.End
public import CatLib.TensorCategory.ExactSequence.Central.Lift
public import CatLib.TensorCategory.Module.DualCenterTensor

/-! # Lift the action end to the Drinfeld center -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open MonoidalOpposite DualModuleCategory
attribute [local instance] endofunctorMonoidalCategory

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteMultitensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]
local notation "D" => DualModuleCategory C M k
local notation "L" => curriedActionMop C M
local notation "J" => centerAction (C := C) (M := M) (k := k)

/-- The action with the outer functor on the left. -/
def rawRight : (M ⥤ M)ᴹᵒᵖ ⥤ C :=
  let := raw_leftAdjoint k C M
  unmopFunctor _ ⋙ (curriedAction C M).rightAdjoint

def rawAdj : L ⊣ rawRight k C M :=
  let := raw_leftAdjoint k C M
  (Adjunction.ofIsLeftAdjoint (curriedAction C M)).comp (unmopEquiv _).symm.toAdjunction

/-- The module structure on an endofunctor gives its relative crossing. -/
def crossings : D ⥤ RelativeCenter L :=
  unmopFunctor _ ⋙ (rightExactModuleFunctor C M M k).ι ⋙ mopFunctor _ ⋙
    ModuleFunctor.toActionCenter C M

instance : (crossings k C M).Full where
  map_surjective f := ⟨(ObjectProperty.homMk (ModuleFunctor.liftActionMap C M f)).mop,rfl⟩

instance : (crossings k C M).Faithful where
  map_injective h := Quiver.Hom.unmop_inj ((rightExactModuleFunctor C M M k).hom_ext
    (ModuleFunctor.Hom.ext (congrArg (fun t => t.f.unmop) h)))

/-- The central lift is computed by projection formulas on the ordinary action end. -/
def lift : D ⥤ Center C :=
  crossings k C M ⋙ (RelativeCenter.liftRight (rawAdj k C M)).1

/-- Forget the equivariance of a module endofunctor. -/
def forgetModule : D ⥤ RightExactLinearFunctor k M M where
  obj F := ⟨F.unmop.obj.toFunctor,F.unmop.property⟩
  map f := ObjectProperty.homMk f.unmop.hom.hom

theorem lift_obj (F : D) :
    ((lift k C M).obj F).1 = (right k C M).obj ((forgetModule k C M).obj F) := rfl

def liftUnderlying : lift k C M ⋙ Center.forget C ≅ forgetModule k C M ⋙ right k C M :=
  NatIso.ofComponents (fun F => Iso.refl _) fun f => by
    simp only [Iso.refl_hom, comp_id, id_comp]
    change (rawAdj k C M).homEquiv _ _
      (((rawAdj k C M).homEquiv _ _).symm (𝟙 _) ≫ ((crossings k C M).map f).f) =
      (rawRight k C M).map ((crossings k C M).map f).f
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, id_comp]

variable [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

def actionComparison :
    𝟭 (Center C) ⋙ RelativeCenter.push L ≅ (J ⋙ Center.forget D) ⋙ crossings k C M :=
  NatIso.ofComponents (fun Z => (translationComparison C M Z).symm) fun f => by
    apply RelativeCenter.Hom.ext
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [comp_id,id_comp]
    rfl

/-- Theorem 3.11 and the adjunction in Theorem 3.14. -/
def liftAdj : (J ⋙ Center.forget D) ⊣ lift k C M :=
  (RelativeCenter.liftRight (rawAdj k C M)).2.restrictFullyFaithful
    (Functor.FullyFaithful.id _) (Functor.FullyFaithful.ofFullyFaithful _)
    (actionComparison k C M) (Iso.refl _)

end CatLib.ActionEnd
