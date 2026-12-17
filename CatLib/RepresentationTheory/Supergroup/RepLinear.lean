/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:19:07 +08:00
-/
module

public import CatLib.RepresentationTheory.Supergroup.RepTensor
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Linear structure on representations of a functor of points -/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [Preadditive C] [MonoidalPreadditive C] {G : CommMon C ⥤ GrpCat.{v}}

instance freeAdditive (A : CommMon C) : (free A).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change (f + g) ▷ A.X = f ▷ A.X + g ▷ A.X
    simp

/-- Change of coefficients respects addition. -/
def changeAdd {A B : CommMon C} (u : A ⟶ B) (X Y : C) :
    ((free A).obj X ⟶ (free A).obj Y) →+ ((free B).obj X ⟶ (free B).obj Y) where
  toFun := change u
  map_zero' := by
    apply (coeff B _ _).injective
    rw [coeff_change, coeff_apply, coeff_apply]
    change ((rightModuleMonad A.X).η.app X ≫ 0) ≫ _ = (rightModuleMonad B.X).η.app X ≫ 0
    simp
  map_add' f g := by
    have h {R : CommMon C} (a b : (free R).obj X ⟶ (free R).obj Y) :
        coeff R X Y (a+b) = coeff R X Y a + coeff R X Y b := by
      rw [coeff_apply, coeff_apply, coeff_apply]
      exact Preadditive.comp_add _ _ _ _ _ _
    apply (coeff B _ _).injective
    rw [coeff_change,h,h,Preadditive.add_comp,coeff_change,coeff_change]

namespace Rep

/-- Intertwiners form a subgroup of the underlying additive group. -/
def intertwining (X Y : Rep G) : AddSubgroup (X.V ⟶ Y.V) where
  carrier := {f | ∀ (A : CommMon C) (g : G.obj A),
    X.act A g ≫ (free A).map f = (free A).map f ≫ Y.act A g}
  zero_mem' := by
    intro A g
    simp
  add_mem' := by
    intro f p hf hp A g
    rw [CategoryTheory.Functor.map_add, Preadditive.comp_add, Preadditive.add_comp,
      hf A g, hp A g]
  neg_mem' := by
    intro f hf A g
    rw [CategoryTheory.Functor.map_neg, Preadditive.comp_neg, Preadditive.neg_comp, hf A g]

/-- Identify the maps in the representation category with the intertwining subgroup. -/
def homEquiv (X Y : Rep G) : (X ⟶ Y) ≃ intertwining X Y where
  toFun f := ⟨f.hom,f.comm⟩
  invFun f := ⟨f.1,f.2⟩

instance : Preadditive (Rep G) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := Hom.ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance : (forget G).Additive where
  map_add := by intros; rfl

@[simp] theorem zero_hom {X Y : Rep G} : (0 : X ⟶ Y).hom = 0 := rfl

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

instance : MonoidalPreadditive (Rep G) := monoidalPreadditive_of_faithful (forget G)

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

instance freeLinear (A : CommMon C) : (free A).Linear k where
  map_smul := by
    intro X Y f a
    apply ObjectProperty.hom_ext
    apply Monad.Algebra.Hom.ext
    change (a • f) ▷ A.X = a • (f ▷ A.X)
    simp

/-- Scalars commute with every action. -/
@[instance_reducible] def homModule (X Y : Rep G) : Module k (X ⟶ Y) := by
  letI : SMul k (X ⟶ Y) := ⟨fun r f => ⟨r • f.hom, fun A g => by
    rw [CategoryTheory.Functor.map_smul, Linear.comp_smul, Linear.smul_comp, f.comm]⟩⟩
  let F := (forget G).mapAddHom (X := X) (Y := Y)
  exact Function.Injective.module k F (fun _ _ h => Hom.ext h) fun _ _ => rfl

instance : Linear k (Rep G) where
  homModule := homModule k
  smul_comp _ _ _ r f g := Hom.ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := Hom.ext (Linear.comp_smul _ _ _ f.hom r g.hom)

instance : (forget G).Linear k where
  map_smul := by intros; rfl

instance : MonoidalLinear k (Rep G) := MonoidalLinear.ofFaithful k (forget G)

end Rep
end CatLib.Supergroup
