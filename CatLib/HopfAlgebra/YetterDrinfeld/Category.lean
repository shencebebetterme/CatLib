/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:42:07 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Colinear
public import CatLib.HopfAlgebra.YetterDrinfeld.Reconstruct
public import CatLib.FusionCategory.Center.Linear

/-! # The linear category of finite-dimensional Yetter–Drinfeld modules

A left coaction of `K` is stored as a right coaction of its coopposite.
Consequently morphisms are actual comodule maps, with a single additional
equation requiring equivariance. The compatibility on objects is EGNO (7.48).
The comparison from the center uses no inverse antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory FiniteRightComodule
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u

/-- A finite-dimensional left-left Yetter–Drinfeld module (EGNO 7.15.2).
The Hopf algebra itself need not be finite dimensional. -/
structure YetterDrinfeldModule (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K] where
  /-- The underlying finite-dimensional left comodule. -/
  comodule : FiniteRightComodule k (Coopposite K)
  /-- The unital left action of the original Hopf algebra. -/
  ρ : K →ₐ[k] Module.End k comodule.obj
  /-- Compatibility of the action and coaction as in equation (7.48). -/
  compatible : YetterDrinfeld.Compatible k K comodule.leftCoaction.coact ρ

namespace YetterDrinfeldModule

variable {k K : Type u} [Field k] [Ring K] [HopfAlgebra k K]

/-- A colinear linear map commuting with the action. -/
structure Hom (X Y : YetterDrinfeldModule k K) where
  /-- Underlying comodule map. -/
  f : X.comodule ⟶ Y.comodule
  /-- Equivariance on vectors. -/
  comm (a : K) (x : X.comodule.obj) : linear f (X.ρ a x) = Y.ρ a (linear f x)

variable {X Y Z : YetterDrinfeldModule k K}

theorem Hom.ext {f g : Hom X Y} (h : f.f = g.f) : f = g := by
  cases f
  cases g
  congr

instance : Category (YetterDrinfeldModule k K) where
  Hom := Hom
  id X := ⟨𝟙 X.comodule, fun _ _ => rfl⟩
  comp f g := ⟨f.f ≫ g.f, fun a x => by
    change linear g.f (linear f.f _) = _
    rw [f.comm, g.comm]
    rfl⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.f = g.f) : f = g := Hom.ext h

@[simp] theorem id_f (X : YetterDrinfeldModule k K) : (𝟙 X : X ⟶ X).f = 𝟙 X.comodule := rfl

@[simp] theorem comp_f (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).f = f.f ≫ g.f := rfl

/-- Forget the left action, retaining the left comodule. -/
@[simps] def forget (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K] :
    YetterDrinfeldModule k K ⥤ FiniteRightComodule k (Coopposite K) where
  obj X := X.comodule
  map f := f.f

instance : (forget k K).Faithful where map_injective h := hom_ext h

/-- The vector subspace of comodule maps cut out by the action equations. -/
def homSubmodule (X Y : YetterDrinfeldModule k K) : Submodule k (X.comodule ⟶ Y.comodule) where
  carrier := {f | ∀ a x, linear f (X.ρ a x) = Y.ρ a (linear f x)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' {f g} hf hg a x := by
    change linear f (X.ρ a x) + linear g (X.ρ a x) = Y.ρ a (linear f x + linear g x)
    rw [hf, hg, map_add]
  smul_mem' r f hf a x := by
    change r • linear f (X.ρ a x) = Y.ρ a (r • linear f x)
    rw [hf, map_smul]

/-- Identify morphisms with the subspace of equivariant comodule maps. -/
def homEquiv (X Y : YetterDrinfeldModule k K) : (X ⟶ Y) ≃ homSubmodule X Y where
  toFun f := ⟨f.f, f.comm⟩
  invFun f := ⟨f.1, f.2⟩

instance : Preadditive (YetterDrinfeldModule k K) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.f g.f h.f)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.f g.f h.f)

instance : (forget k K).Additive where map_add := by intros; rfl

instance : Linear k (YetterDrinfeldModule k K) where
  homModule X Y := by
    letI : SMul k (X ⟶ Y) := ⟨fun r f => (homEquiv X Y).symm (r • homEquiv X Y f)⟩
    exact Function.Injective.module k ((forget k K).mapAddHom (X := X) (Y := Y))
      (fun _ _ h => hom_ext h) fun _ _ => rfl
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.f g.f)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.f r g.f)

instance : (forget k K).Linear k where map_smul := by intros; rfl

@[simp] theorem zero_f : (0 : X ⟶ Y).f = 0 := rfl
@[simp] theorem add_f (f g : X ⟶ Y) : (f + g).f = f.f + g.f := rfl
@[simp] theorem smul_f (r : k) (f : X ⟶ Y) : (r • f).f = r • f.f := rfl

/-- The Hom spaces are finite dimensional even for infinite-dimensional `K`. -/
instance (X Y : YetterDrinfeldModule k K) : FiniteDimensional k (X ⟶ Y) :=
  FiniteDimensional.of_injective ((forget k K).mapLinearMap k) (forget k K).map_injective

variable (k K)
local notation "C" => FiniteRightComodule k (Coopposite K)

/-- Recover a Yetter–Drinfeld module from the inverse half-braiding. -/
def fromCenter : Center C ⥤ YetterDrinfeldModule k K where
  obj Z := ⟨Z.1, YetterDrinfeld.action k (Coopposite K) Z, YetterDrinfeld.action_compatible k K Z⟩
  map f := ⟨f.f, YetterDrinfeld.action_comm k (Coopposite K) f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem fromCenter_obj_comodule (Z : Center C) :
    ((fromCenter k K).obj Z).comodule = Z.1 := rfl

theorem fromCenter_obj_ρ (Z : Center C) :
    ((fromCenter k K).obj Z).ρ = YetterDrinfeld.action k (Coopposite K) Z := rfl

@[simp] theorem fromCenter_map_f {Z W : Center C} (f : Z ⟶ W) :
    ((fromCenter k K).map f).f = f.f := rfl

instance : (fromCenter k K).Additive where map_add := by intros; rfl
instance : (fromCenter k K).Linear k where map_smul := by intros; rfl

/-- A comodule map intertwining the reconstructed actions is precisely a central map. -/
def fromCenterFullyFaithful : (fromCenter k K).FullyFaithful where
  preimage {Z W} f := ⟨f.f,
    YetterDrinfeld.comm_of_action k (Coopposite K) (Z := Z) (W := W) f.f f.comm⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (fromCenter k K).Full := (fromCenterFullyFaithful k K).full
instance : (fromCenter k K).Faithful := (fromCenterFullyFaithful k K).faithful

end YetterDrinfeldModule
end CatLib
