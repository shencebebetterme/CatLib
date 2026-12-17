/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:43:55 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.ModuleTranslation
public import CatLib.TensorCategory.Module.LeftActionFunctor

/-! # How translated degrees change under a module functor (EGNO 7.12.24)

An equivariant functor preserves the degree of an endomorphism. Changing
the base module by right translation by `x` changes degree `g` to
`x⁻¹ g x`. Isomorphisms of function modules preserve these equations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations.ModuleFrame
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k G : Type u} [Field k] [Group G] [Fintype G]
  {M : Type v} {N : Type w} [Category.{u} M] [Category.{u} N]
  [MonoidalLeftAction (FDRep k G) M] [MonoidalLeftAction (FDRep k G) N]

local notation "A" => Mon.X (functionAlgebra k G)
variable {S T : LeftActionModules M (functionAlgebra k G).X} {g : G} {f : S.A ⟶ S.A}

/-- The lineator intertwines the translated algebra actions. -/
@[reassoc] theorem map_proj (F : M ⥤ N) [F.LaxLeftLinear (FDRep k G)]
    (S : LeftActionModules M (A)) (g : G) :
    proj ((LeftActionModules.mapFunctor (A) F).obj S) g =
      μₗ F (A) S.A ≫ F.map (proj S g) := by
  change translate k G g ⊵ₗ F.obj S.A ≫ μₗ F (A) S.A ≫ F.map S.a = _
  rw [μₗ_naturality_left_assoc, proj, Functor.map_comp]

/-- Mapping a homogeneous endomorphism does not change its label. -/
theorem map_homogeneous (F : M ⥤ N) [F.LaxLeftLinear (FDRep k G)]
    (hf : proj S g ≫ f = (A) ⊴ₗ f ≫ S.a) :
    proj ((LeftActionModules.mapFunctor (A) F).obj S) g ≫ F.map f =
      (A) ⊴ₗ F.map f ≫ ((LeftActionModules.mapFunctor (A) F).obj S).a := by
  rw [map_proj, Category.assoc, ← F.map_comp, hf, F.map_comp]
  exact (μₗ_naturality_right_assoc F (A) f (F.map S.a)).symm

/-- Translation of the object conjugates the degree. -/
theorem translate_homogeneous (x : G) (hf : proj S g ≫ f = (A) ⊴ₗ f ≫ S.a) :
    proj ((translation k M x).functor.obj S) (x⁻¹ * g * x) ≫ f =
      (A) ⊴ₗ f ≫ ((translation k M x).functor.obj S).a := by
  change (translate k G (x⁻¹ * g * x) ⊵ₗ S.A ≫ proj S x) ≫ f = (A) ⊴ₗ f ≫ proj S x
  rw [← proj_mul, ← mul_assoc x, mul_inv_cancel_left, proj_mul, Category.assoc, hf,
    ← action_exchange_assoc]
  rfl

/-- Every module map intertwines all translated projections. -/
@[reassoc] theorem proj_natural (u : S ⟶ T) (g : G) :
    proj S g ≫ u.f = (A) ⊴ₗ u.f ≫ proj T g := by
  have e : (A) ⊴ₗ u.f ≫ T.a = S.a ≫ u.f := u.h
  rw [proj, proj, Category.assoc, action_exchange_assoc, e]

/-- Conjugating by an isomorphism of modules preserves the degree. -/
theorem iso_homogeneous (i : S ≅ T) (hf : proj S g ≫ f = (A) ⊴ₗ f ≫ S.a) :
    proj T g ≫ (i.inv.f ≫ f) ≫ i.hom.f =
      (A) ⊴ₗ ((i.inv.f ≫ f) ≫ i.hom.f) ≫ T.a := by
  have e : (A) ⊴ₗ i.hom.f ≫ T.a = S.a ≫ i.hom.f := i.hom.h
  rw [Category.assoc i.inv.f, proj_natural_assoc, ← Category.assoc (proj S g), hf,
    Category.assoc, actionHomRight_comp, actionHomRight_comp, Category.assoc,
    Category.assoc, e]

end CatLib.FiniteGroupRepresentations.ModuleFrame
