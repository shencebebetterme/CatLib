/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:26:20 +08:00
-/
module

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Bimonads and tensor products of Eilenberg–Moore algebras

The opmonoidal structure is compatible with the multiplication and unit.
The tensor product on modules is created by the forgetful functor.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An opmonoidal monad in the sense of Bruguières and Virelizier. -/
class IsBimonad (T : Monad C) extends T.toFunctor.OplaxMonoidal where
  unit_tensor (X Y : C) :
    T.η.app (X ⊗ Y) ≫ δ X Y = T.η.app X ⊗ₘ T.η.app Y
  unit_one : T.η.app (𝟙_ C) ≫ η = 𝟙 _
  mul_tensor (X Y : C) :
    T.μ.app (X ⊗ Y) ≫ δ X Y =
      T.map (δ X Y) ≫ δ (T.obj X) (T.obj Y) ≫ (T.μ.app X ⊗ₘ T.μ.app Y)
  mul_one : T.μ.app (𝟙_ C) ≫ η = T.map η ≫ η

attribute [reassoc] IsBimonad.unit_tensor IsBimonad.mul_tensor

namespace Bimonad
open IsBimonad
variable (T : Monad C) [IsBimonad T]

def unit : T.Algebra := ⟨𝟙_ C,η T.toFunctor,unit_one,mul_one⟩

variable {T}

def tensor (M N : T.Algebra) : T.Algebra where
  A := M.A ⊗ N.A
  a := δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)
  unit := by rw [unit_tensor_assoc,tensorHom_comp_tensorHom,M.unit,N.unit,tensorHom_id,id_whiskerRight]
  assoc := by
    rw [mul_tensor_assoc,tensorHom_comp_tensorHom,M.assoc,N.assoc,
      Functor.map_comp,Category.assoc,← δ_natural_assoc,tensorHom_comp_tensorHom]

def tensorMap {M N P Q : T.Algebra} (f : M ⟶ N) (g : P ⟶ Q) :
    tensor M P ⟶ tensor N Q where
  f := f.f ⊗ₘ g.f
  h := by
    change T.map _ ≫ δ T.toFunctor _ _ ≫ _ = (δ T.toFunctor _ _ ≫ _) ≫ _
    rw [← δ_natural_assoc,Category.assoc,tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom,f.h,g.h]

def associatorIso (M N P : T.Algebra) : tensor (tensor M N) P ≅ tensor M (tensor N P) :=
  Monad.Algebra.isoMk (α_ M.A N.A P.A) (by
    dsimp only [tensor]
    have e {X Y Z W V : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ V) :
        (f ≫ g) ⊗ₘ h = f ▷ W ≫ (g ⊗ₘ h) := by simp [tensorHom_def]
    have d {X Y Z W V : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : W ⟶ V) :
        h ⊗ₘ (f ≫ g) = W ◁ f ≫ (h ⊗ₘ g) := by simp [tensorHom_def']
    rw [d,e,Category.assoc,Category.assoc,associator_naturality,associativity_assoc])

def leftIso (M : T.Algebra) : tensor (unit T) M ≅ M :=
  Monad.Algebra.isoMk (λ_ M.A) (by
    dsimp only [tensor,unit]
    rw [tensorHom_def,Category.assoc,Category.assoc,leftUnitor_naturality,left_unitality_hom_assoc])

def rightIso (M : T.Algebra) : tensor M (unit T) ≅ M :=
  Monad.Algebra.isoMk (ρ_ M.A) (by
    dsimp only [tensor,unit]
    rw [tensorHom_def',Category.assoc,Category.assoc,rightUnitor_naturality,right_unitality_hom_assoc])

instance tensorStruct : MonoidalCategoryStruct T.Algebra where
  tensorObj := tensor
  tensorHom := tensorMap
  whiskerLeft M _ _ f := ⟨M.A ◁ f.f, by
    have h := (tensorMap (𝟙 M) f).h
    simpa only [tensorMap,Monad.Algebra.id_f,id_tensorHom] using h⟩
  whiskerRight f M := ⟨f.f ▷ M.A, by
    have h := (tensorMap f (𝟙 M)).h
    simpa only [tensorMap,Monad.Algebra.id_f,tensorHom_id] using h⟩
  tensorUnit := unit T
  associator := associatorIso
  leftUnitor := leftIso
  rightUnitor := rightIso

variable (T)

def inducingData : Monoidal.InducingFunctorData T.forget where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq M {_ _} f := by
    change M.A ◁ f.f = 𝟙 _ ≫ M.A ◁ f.f ≫ 𝟙 _
    simp
  whiskerRight_eq f M := by
    change f.f ▷ M.A = 𝟙 _ ≫ f.f ▷ M.A ≫ 𝟙 _
    simp
  tensorHom_eq f g := by
    change f.f ⊗ₘ g.f = 𝟙 _ ≫ (f.f ⊗ₘ g.f) ≫ 𝟙 _
    simp
  associator_eq M N P := by
    change (α_ M.A N.A P.A).hom = _
    simp [Monad.forget]
    change _ = 𝟙 _ ≫ (𝟙 (M.A ⊗ N.A) ▷ P.A) ≫ (α_ M.A N.A P.A).hom
    simp
  leftUnitor_eq M := by
    change (λ_ M.A).hom = _
    simp [Monad.forget]
    change _ = 𝟙 _ ≫ 𝟙 (𝟙_ C) ▷ M.A ≫ (λ_ M.A).hom
    simp
  rightUnitor_eq M := by
    change (ρ_ M.A).hom = _
    simp [Monad.forget]
    change _ = 𝟙 _ ≫ M.A ◁ 𝟙 (𝟙_ C) ≫ (ρ_ M.A).hom
    simp

instance monoidal : MonoidalCategory T.Algebra := Monoidal.induced _ (inducingData T)

instance forgetMonoidal : T.forget.Monoidal :=
  (Monoidal.fromInducedCoreMonoidal _ (inducingData T)).toMonoidal

end Bimonad
end CatLib
