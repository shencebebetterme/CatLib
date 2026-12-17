/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:34:13 +08:00
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite free copowers in a linear additive category

A finite free `k`-module `V` acts on an object `X` by a biproduct
of `dim V` copies of `X`. The natural parametrization by vectors gives
`Hom(V ⊙ X,Y) ≃ₗ[k] (V →ₗ[k] Hom(X,Y))`, independent of coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteCopower
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [CommRing k] [StrongRankCondition k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] (V : Type*) [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
  (X : C)

local notation "b" => Module.finBasis k V
local notation "Z" => fun _ : Fin (Module.finrank k V) => X

/-- The finite copower `V ⊙ X`, presented in the chosen basis. -/
abbrev obj : C := ⨁ (Z)

/-- The column `ι(v) : X ⟶ V ⊙ X` with entries the coordinates of `v`. -/
def ι : V →ₗ[k] (X ⟶ obj k V X) :=
  (b).constr k (biproduct.ι (Z))

@[simp] theorem ι_basis (i : Fin (Module.finrank k V)) :
    ι k V X ((b) i) = biproduct.ι (Z) i := by simp [ι]

variable {V X}

/-- The map out of the copower corresponding to the linear family `f`. -/
def desc {Y : C} (f : V →ₗ[k] (X ⟶ Y)) : obj k V X ⟶ Y :=
  biproduct.desc (fun i => f ((b) i))

@[reassoc] theorem ι_desc {Y : C} (f : V →ₗ[k] (X ⟶ Y)) (v : V) :
    ι k V X v ≫ desc k f = f v := by
  rw [← (b).sum_repr v, map_sum, map_sum, Preadditive.sum_comp]
  simp only [map_smul, Linear.smul_comp, ι_basis, desc, biproduct.ι_desc]

theorem hom_ext {Y : C} {f g : obj k V X ⟶ Y}
    (h : ∀ v : V, ι k V X v ≫ f = ι k V X v ≫ g) : f = g := by
  apply biproduct.hom_ext'
  intro i
  simpa only [ι_basis] using h ((b) i)

/-- The universal property of the finite copower as a linear equivalence. -/
def homEquiv (V : Type*) [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V] (X Y : C) :
    (obj k V X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y)) where
  toFun f := {
    toFun v := ι k V X v ≫ f
    map_add' v w := by rw [map_add, Preadditive.add_comp]
    map_smul' r v := by rw [map_smul, Linear.smul_comp]; rfl }
  invFun := desc k
  left_inv f := hom_ext k (fun _ => ι_desc k _ _)
  right_inv f := LinearMap.ext (fun _ => ι_desc k f _)
  map_add' f g := LinearMap.ext (fun _ => Preadditive.comp_add ..)
  map_smul' r f := LinearMap.ext (fun _ => Linear.comp_smul ..)

variable (V X)

/-- Projection along a covector `l` with entries `l(bᵢ) id_X`. -/
def π (l : V →ₗ[k] k) : obj k V X ⟶ X :=
  desc k (l.smulRight (𝟙 X))

@[reassoc] theorem pair (v : V) (l : V →ₗ[k] k) :
    ι k V X v ≫ π k V X l = l v • 𝟙 X := ι_desc k _ v

/-- Resolving the identity in any basis, `∑ᵢ ι(cᵢ) π(cᵢ*) = id`. -/
theorem total {ι' : Type*} [Fintype ι'] (c : Module.Basis ι' k V) :
    ∑ i, π k V X (c.coord i) ≫ ι k V X (c i) = 𝟙 (obj k V X) := by
  apply hom_ext k
  intro v
  rw [Preadditive.comp_sum, Category.comp_id]
  simp only [pair_assoc, Linear.smul_comp, Category.id_comp, Module.Basis.coord_apply]
  simp_rw [← map_smul]
  rw [← map_sum, c.sum_repr]

section Functor
variable {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D)

/-- Images of the columns remain jointly epic under any additive functor. -/
theorem map_hom_ext [F.Additive] {Y : D} {f g : F.obj (obj k V X) ⟶ Y}
    (h : ∀ v : V, F.map (ι k V X v) ≫ f = F.map (ι k V X v) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← total k V X (b),
    F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [F.map_comp, Category.assoc, h]

variable [Linear k D] [F.Linear k]

/-- Descend a family from `F X` along the images of the columns. -/
def mapDesc {Y : D} (f : V →ₗ[k] (F.obj X ⟶ Y)) : F.obj (obj k V X) ⟶ Y :=
  ∑ i, F.map (π k V X ((b).coord i)) ≫ f ((b) i)

@[reassoc] theorem map_ι_mapDesc {Y : D} (f : V →ₗ[k] (F.obj X ⟶ Y)) (v : V) :
    F.map (ι k V X v) ≫ mapDesc k V X F f = f v := by
  rw [mapDesc, Preadditive.comp_sum]
  simp only [← Category.assoc, ← F.map_comp, pair, F.map_smul, F.map_id, Linear.smul_comp,
    Category.id_comp, Module.Basis.coord_apply]
  simp_rw [← map_smul]
  rw [← map_sum, (b).sum_repr]

variable [F.Additive] [HasFiniteBiproducts D] {Y : D}
  {W : Type*} [AddCommGroup W] [Module k W] [Module.Free k W] [Module.Finite k W]

/-- A linear functor commutes with finite copowers. We allow simultaneous
changes of the vector coordinates by `e` and of the generator by `u`. -/
def mapIso (u : F.obj X ≅ Y) (e : V ≃ₗ[k] W) : F.obj (obj k V X) ≅ obj k W Y where
  hom := mapDesc k V X F {
    toFun v := u.hom ≫ ι k W Y (e v)
    map_add' x y := by simp [Preadditive.comp_add]
    map_smul' r x := by simp [Linear.comp_smul] }
  inv := desc k {
    toFun w := u.inv ≫ F.map (ι k V X (e.symm w))
    map_add' x y := by simp [Preadditive.comp_add]
    map_smul' r x := by simp [Linear.comp_smul] }
  hom_inv_id := by
    apply map_hom_ext k V X F
    intro v
    rw [map_ι_mapDesc_assoc, Category.comp_id]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, ι_desc,
      LinearEquiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  inv_hom_id := by
    apply hom_ext k
    intro w
    rw [ι_desc_assoc, Category.comp_id]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Category.assoc, map_ι_mapDesc,
      LinearEquiv.apply_symm_apply, Iso.inv_hom_id_assoc]

@[reassoc] theorem map_ι_mapIso_hom (u : F.obj X ≅ Y) (e : V ≃ₗ[k] W) (v : V) :
    F.map (ι k V X v) ≫ (mapIso k V X F u e).hom = u.hom ≫ ι k W Y (e v) :=
  map_ι_mapDesc k V X F _ v

end Functor

end CatLib.FiniteCopower
