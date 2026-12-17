/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:24:59 +08:00
-/
module

public import CatLib.RepresentationTheory.ProjectiveRightAction
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! # Finite-dimensional projective representations (EGNO 7.4.9)

For a normalized Schur multiplier `ψ`, the chosen linear operators satisfy
`ρ g * ρ h = ψ g h • ρ (g * h)` in left-action order. Keeping these operators
makes the intertwining condition literal. We can form the category for any
factor set, since the cocycle and normalization laws are needed only to
construct nonzero objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v

/-- A finite-dimensional left representation with specified Schur multiplier. -/
structure ProjectiveRep {k : Type u} {H : Type v} [Field k] [Group H] (ψ : H → H → kˣ) where
  /-- The underlying vector space. -/
  V : ModuleCat.{u} k
  /-- The dimension is finite even when the group is infinite. -/
  [finite : FiniteDimensional k V]
  /-- Linear lifts of the projective action. -/
  ρ : H → Module.End k V
  /-- The lift of the identity is normalized. -/
  ρ_one : ρ 1 = 1
  /-- The prescribed multiplier measures the failure of multiplicativity. -/
  ρ_mul (g h : H) : ρ g * ρ h = (ψ g h : k) • ρ (g * h)

namespace ProjectiveRep
attribute [instance] finite
attribute [simp] ρ_one

variable {k : Type u} {H : Type v} [Field k] [Group H] {ψ : H → H → kˣ}
variable {X Y Z : ProjectiveRep ψ}

@[simp] theorem ρ_one_apply (X : ProjectiveRep ψ) (x : X.V) : X.ρ 1 x = x := by
  rw [X.ρ_one]; rfl

theorem ρ_mul_apply (X : ProjectiveRep ψ) (g h : H) (x : X.V) :
    X.ρ g (X.ρ h x) = (ψ g h : k) • X.ρ (g * h) x :=
  LinearMap.congr_fun (X.ρ_mul g h) x

/-- Each lift is invertible, by the projective product formulas at `g⁻¹,g` and `g,g⁻¹`. -/
theorem ρ_bijective (X : ProjectiveRep ψ) (g : H) : Function.Bijective (X.ρ g) := by
  constructor
  · intro x y h
    have a := congrArg (X.ρ g⁻¹) h
    rw [X.ρ_mul_apply, X.ρ_mul_apply, inv_mul_cancel, X.ρ_one_apply, X.ρ_one_apply] at a
    exact smul_right_injective X.V (ψ g⁻¹ g).ne_zero a
  · intro x
    refine ⟨(ψ g g⁻¹ : k)⁻¹ • X.ρ g⁻¹ x, ?_⟩
    rw [map_smul, X.ρ_mul_apply, mul_inv_cancel, X.ρ_one_apply, inv_smul_smul₀ (ψ g g⁻¹).ne_zero]

/-- The projective lifts as elements of the general linear group. -/
def ρEquiv (X : ProjectiveRep ψ) (g : H) : X.V ≃ₗ[k] X.V :=
  LinearEquiv.ofBijective (X.ρ g) (X.ρ_bijective g)

@[simp] theorem ρEquiv_apply (X : ProjectiveRep ψ) (g : H) (x : X.V) :
    X.ρEquiv g x = X.ρ g x := rfl

/-- A left projective action is a right action of the opposite group,
with the two arguments of the multiplier reversed. -/
def toProjectiveRightAction (X : ProjectiveRep ψ) :
    ProjectiveRightAction (fun g h : Hᵐᵒᵖ => ψ h.unop g.unop) X.V where
  act g := X.ρEquiv g.unop
  one := X.ρ_one_apply
  comp g h := X.ρ_mul_apply h.unop g.unop

/-- A morphism commutes with the specified lifts. -/
structure Hom (X Y : ProjectiveRep ψ) where
  /-- Underlying linear map. -/
  hom : X.V ⟶ Y.V
  /-- Equivariance, evaluated on a vector. -/
  comm (g : H) (x : X.V) : hom.hom (X.ρ g x) = Y.ρ g (hom.hom x)

theorem Hom.ext {f g : Hom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

instance : Category (ProjectiveRep ψ) where
  Hom := Hom
  id X := ⟨𝟙 X.V, fun _ _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun a x => by
    change g.hom.hom (f.hom.hom _) = _
    rw [f.comm, g.comm]; rfl⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc ..)

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] theorem id_hom (X : ProjectiveRep ψ) : (𝟙 X : X ⟶ X).hom = 𝟙 X.V := rfl
@[simp] theorem comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- An invertible intertwiner gives an isomorphism of projective representations. -/
def isoMk (i : X.V ≅ Y.V)
    (h : ∀ g x, i.hom.hom (X.ρ g x) = Y.ρ g (i.hom.hom x)) : X ≅ Y where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, fun g y => by
    apply i.toLinearEquiv.injective
    change i.toLinearEquiv (i.toLinearEquiv.symm _) = i.hom.hom (X.ρ g _)
    rw [LinearEquiv.apply_symm_apply, h]
    exact congrArg (Y.ρ g) (i.toLinearEquiv.apply_symm_apply y).symm⟩
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

@[simp] theorem isoMk_hom_hom (i : X.V ≅ Y.V) (h) :
    (isoMk (X := X) (Y := Y) i h).hom.hom = i.hom := rfl

@[simp] theorem isoMk_inv_hom (i : X.V ≅ Y.V) (h) :
    (isoMk (X := X) (Y := Y) i h).inv.hom = i.inv := rfl

variable (ψ) in
/-- Forget the projective group action. -/
@[simps] def forget : ProjectiveRep ψ ⥤ ModuleCat.{u} k where
  obj X := X.V
  map f := f.hom

instance : (forget ψ).Faithful where
  map_injective h := hom_ext h

instance : (forget ψ).ReflectsIsomorphisms where
  reflects f hf := by
    let : IsIso f.hom := hf
    exact (isoMk (asIso f.hom) f.comm).isIso_hom

/-- The vector space cut out by the intertwining conditions. -/
def homSubmodule (X Y : ProjectiveRep ψ) : Submodule k (X.V →ₗ[k] Y.V) where
  carrier := {f | ∀ g x, f (X.ρ g x) = Y.ρ g (f x)}
  zero_mem' _ _ := (map_zero _).symm
  add_mem' {f g} hf hg a x := by simp [hf a x, hg a x]
  smul_mem' r f hf a x := by simp [hf a x]

/-- The categorical Hom is the subspace of intertwiners. -/
def homEquiv (X Y : ProjectiveRep ψ) : (X ⟶ Y) ≃ homSubmodule X Y where
  toFun f := ⟨f.hom.hom, f.comm⟩
  invFun f := ⟨ModuleCat.ofHom f.val, f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (ProjectiveRep ψ) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := hom_ext (Preadditive.add_comp _ _ _ f.hom g.hom h.hom)
  comp_add _ _ _ f g h := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom h.hom)

instance : (forget ψ).Additive where map_add := by intros; rfl

@[simp] theorem zero_hom : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] theorem add_hom (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := rfl

/-- Scalar multiplication is pointwise. -/
@[instance_reducible] def homModule (X Y : ProjectiveRep ψ) : Module k (X ⟶ Y) := by
  letI : SMul k (X ⟶ Y) := ⟨fun r f => (homEquiv X Y).symm (r • homEquiv X Y f)⟩
  let F := (forget ψ).mapAddHom (X := X) (Y := Y)
  exact Function.Injective.module k F (fun _ _ h => hom_ext h) fun _ _ => rfl

instance : Linear k (ProjectiveRep ψ) where
  homModule := homModule
  smul_comp _ _ _ r f g := hom_ext (Linear.smul_comp _ _ _ r f.hom g.hom)
  comp_smul _ _ _ f r g := hom_ext (Linear.comp_smul _ _ _ f.hom r g.hom)

@[simp] theorem smul_hom (r : k) (f : X ⟶ Y) : (r • f).hom = r • f.hom := rfl

instance : (forget ψ).Linear k where map_smul := by intros; rfl

/-- Linear identification with the subspace of intertwiners. -/
def homLinearEquiv (X Y : ProjectiveRep ψ) : (X ⟶ Y) ≃ₗ[k] homSubmodule X Y :=
  { homEquiv X Y with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

instance (X Y : ProjectiveRep ψ) : FiniteDimensional k (X ⟶ Y) :=
  (homLinearEquiv X Y).symm.finiteDimensional

end ProjectiveRep
end CatLib
