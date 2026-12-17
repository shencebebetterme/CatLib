/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:41:42 +08:00
-/
module

public import CatLib.TwoCategory.Local.Semisimple

/-! # Adjoints preserve module braidings

Use the mate equation for an ordinary module adjunction. Transposing
the two sides of the holonomy square gives the corresponding square for
the other adjoint. Compare Décoppet–Xu, Proposition 2.3.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
open Functor.OplaxLeftLinear
variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {M N : BraidedModCat.{v,u} k C}

section
variable {F : M.base ⟶ N.base} {G : N.base ⟶ M.base}

/-- The commuting square in terms of the inverse lineator. -/
theorem preserves_iff :
    preserves M N F ↔ ∀ (X : C) (m : M.base),
      F.obj.toFunctor.map (M.σ X m) ≫ δₗ F.obj.toFunctor X m =
        δₗ F.obj.toFunctor X m ≫ N.σ X (F.obj.toFunctor.obj m) := by
  constructor
  · intro h X m
    apply (cancel_epi (μₗ F.obj.toFunctor X m)).mp
    rw [← Category.assoc, ← h X m, Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ,
      Functor.LeftLinear.μₗ_comp_δₗ_assoc, Category.comp_id]
  · intro h X m
    apply (cancel_epi (δₗ F.obj.toFunctor X m)).mp
    rw [← Category.assoc, ← h X m, Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ,
      Functor.LeftLinear.δₗ_comp_μₗ_assoc, Category.comp_id]

/-- Locality passes to a right adjoint whose lineator is the mate. -/
theorem preserves_right (d : RightExactModuleFunctor.AdjunctionData F G)
    (p : preserves M N F) : preserves N M G := by
  intro X n
  apply (d.adj.homEquiv _ _).symm.injective
  simp only [CategoryTheory.Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  erw [d.adj.counit.naturality (N.σ X n), d.mate X n, reassoc_of% (d.mate X n),
    reassoc_of% ((preserves_iff.mp p) X (G.obj.toFunctor.obj n)),
    σ_natural N X (d.adj.counit.app n)]
  rfl

/-- Locality passes to a left adjoint by the unit version of the mate condition. -/
theorem preserves_left (d : RightExactModuleFunctor.AdjunctionData F G)
    (p : preserves N M G) : preserves M N F := by
  apply preserves_iff.mpr
  intro X m
  apply (d.adj.homEquiv _ _).injective
  have unit := (ModuleAdjunction.mate_iff d.adj X).mpr (d.mate X)
  simp only [CategoryTheory.Adjunction.homEquiv_unit, Functor.map_comp]
  erw [← Category.assoc, ← d.adj.unit.naturality (M.σ X m), Category.assoc, unit m,
    reassoc_of% (unit m), ← p X _, reassoc_of% (σ_natural M X (d.adj.unit.app m))]
  rfl

/-- The two mate formulas express an equivalence of locality conditions. -/
theorem preserves_mate (d : RightExactModuleFunctor.AdjunctionData F G) :
    preserves M N F ↔ preserves N M G :=
  ⟨preserves_right d, preserves_left d⟩

end

/-- A module adjunction between braided functors is already local. -/
def liftAdjunction {F : M ⟶ N} {G : N ⟶ M}
    (a : Bicategory.Adjunction F.obj G.obj) : Bicategory.Adjunction F G where
  unit := ObjectProperty.homMk a.unit
  counit := ObjectProperty.homMk a.counit
  left_triangle := ObjectProperty.hom_ext _ a.left_triangle
  right_triangle := ObjectProperty.hom_ext _ a.right_triangle

variable [RigidCategory C] [EnoughProjectives C]

/-- Right adjoint with the original counit in the module category. -/
def rightAdjointData (F : M ⟶ N) : Σ G : N ⟶ M, Bicategory.Adjunction F G := by
  let a := RightExactModuleFunctor.rightAdjointData F.obj N.base.exactAction
  exact ⟨⟨a.1, preserves_right a.2 F.property⟩,
    liftAdjunction (ModCat.adjunction (F := F.obj) (G := a.1) a.2)⟩

/-- Left adjoint with the original unit in the module category. -/
def leftAdjointData (F : M ⟶ N) : Σ G : N ⟶ M, Bicategory.Adjunction G F := by
  let a := RightExactModuleFunctor.leftAdjointData F.obj M.base.exactAction
  exact ⟨⟨a.1, preserves_left a.2 F.property⟩,
    liftAdjunction (ModCat.adjunction (F := a.1) (G := F.obj) a.2)⟩

instance : HasAdjoints (BraidedModCat.{v,u} k C) where
  isLeftAdjoint F := Bicategory.IsLeftAdjoint.mk (rightAdjointData F).2
  isRightAdjoint F := Bicategory.IsRightAdjoint.mk (leftAdjointData F).2

end CatLib.TwoCategory.TwoVect.BraidedModCat
