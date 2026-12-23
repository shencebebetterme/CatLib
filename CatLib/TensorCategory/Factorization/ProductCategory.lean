/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:53:09 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OrbitQuotient
public import CatLib.CategoryTheory.Abelian.SubquotientImageFinite

/-! # The intrinsic abelian category of products -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable (k : Type l) [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (j : C ⥤ B) [j.Additive] [j.Monoidal] [IsTensorFunctor k j]

def orbitGenerator (k : Type l) [Field k] (C : Type*) [Category.{v} C]
    [FiniteTensorCategory k C] : C :=
  (FiniteAbelianCategory.exists_projective_separator (C := C) k).choose

/-- Fixing a generator in the second variable presents the orbit as
the subquotient image of an additive functor. -/
abbrev products (k : Type l) [Field k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    (i : A ⥤ B) (j : C ⥤ B) : ObjectProperty B :=
  subquotientImage (i ⋙ tensorRight (j.obj (orbitGenerator k C)))

local notation "O" => products k i j
local notation "G" => orbitGenerator k C

theorem products_iff (Z : B) : (O) Z ↔ Orbit (k := k) i j Z := by
  constructor
  · rintro ⟨X,h⟩
    exact ⟨X,G,h⟩
  intro h
  obtain ⟨X,Y,f,hf⟩ := orbit_quotient k i j h
  let := TensorFunctor.colimits k (F := j)
  have sep : IsSeparator (G) :=
    (FiniteAbelianCategory.exists_projective_separator (C := C) k).choose_spec.2
  let n := Module.finrank k ((G) ⟶ Y)
  let V (_ : Fin n) := G
  let U (_ : Fin n) := X
  let a : (⨁ V) ⟶ Y := biproduct.desc (Module.finBasis k ((G) ⟶ Y))
  have : Epi a := FiniteRightAdjoint.epi_basisDesc k (G) Y sep
  let L := i ⋙ tensorRight (j.obj (G))
  let R := j ⋙ tensorLeft (i.obj X)
  let e : L.obj (⨁ U) ≅ R.obj (⨁ V) := L.mapBiproduct U ≪≫ (R.mapBiproduct V).symm
  have : Epi (R.map a) := by
    change Epi (i.obj X ◁ j.map a)
    simpa only [id_tensorHom] using MultiringCategory.epi_tensorHom k (𝟙 (i.obj X)) (j.map a)
  exact ⟨⨁ U,_,𝟙 _,e.hom ≫ R.map a ≫ f,inferInstance,by infer_instance⟩

omit [IsAlgClosed k] [j.Additive] [j.Monoidal] [IsTensorFunctor k j] in
theorem finite_products : FiniteAbelianCategory k (O).FullSubcategory := by
  let := TensorFunctor.colimits k (F := i)
  let := (tensorRightAdjunction (j.obj (G)) ((j.obj (G))ᘁ)).isLeftAdjoint
  exact subquotientImage.finiteAbelian k _

def pair (X : A) (Y : C) : (O).FullSubcategory :=
  ⟨i.obj X ⊗ j.obj Y,(products_iff k i j _).mpr ⟨X,Y,IsSubquotientOf.refl _⟩⟩

end CatLib.FiniteFactorization
