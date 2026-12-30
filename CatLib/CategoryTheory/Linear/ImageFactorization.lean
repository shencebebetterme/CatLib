/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:41:17 +08:00
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import CatLib.CategoryTheory.RetractImage

/-! # The ideal of morphisms factoring through functor values -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits
open scoped ZeroObject
variable (k : Type*) [Semiring k] {A C : Type*} [Category* A] [Category* C]
    [Preadditive A] [HasFiniteBiproducts A] [Preadditive C] [Linear k C]
    (F : A ⥤ C) [F.PreservesZeroMorphisms]

/-- Closure under addition uses only binary biproducts in the source
and preservation of zero morphisms. -/
def imageFactorizations (X Y : C) : Submodule k (X ⟶ Y) where
  carrier := {f | ∃ (a : A) (p : X ⟶ F.obj a) (i : F.obj a ⟶ Y), p ≫ i = f}
  zero_mem' := ⟨0, 0, 0, zero_comp⟩
  add_mem' := by
    rintro _ _ ⟨a,p,i,rfl⟩ ⟨b,q,j,rfl⟩
    let := hasBinaryBiproducts_of_finite_biproducts A
    refine ⟨a ⊞ b, (p ≫ F.map biprod.inl) + (q ≫ F.map biprod.inr),
      (F.map biprod.fst ≫ i) + (F.map biprod.snd ≫ j), ?_⟩
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      ← F.map_comp_assoc, biprod.inl_fst, biprod.inr_snd, biprod.inl_snd, biprod.inr_fst,
      F.map_id, F.map_zero, Category.id_comp, zero_comp, comp_zero, zero_add, add_zero]
  smul_mem' := by
    rintro a _ ⟨b,p,i,rfl⟩
    exact ⟨b,a • p,i,Linear.smul_comp _ _ _ _ _ _⟩

theorem id_mem_imageFactorizations_iff (X : C) :
    𝟙 X ∈ imageFactorizations k F X X ↔ ∃ a, Nonempty (Retract X (F.obj a)) := by
  exact ⟨fun ⟨a,p,i,e⟩ => ⟨a,⟨⟨p,i,e⟩⟩⟩,
    fun ⟨a,⟨r⟩⟩ => ⟨a,r.i,r.r,r.retract⟩⟩

/-- A fully faithful functor from an idempotent complete category
contains an object in its essential image precisely when its identity
factors through a functor value. -/
theorem id_mem_imageFactorizations_iff_essImage [IsIdempotentComplete A]
    [F.Full] [F.Faithful] (X : C) :
    𝟙 X ∈ imageFactorizations k F X X ↔ F.essImage X := by
  rw [id_mem_imageFactorizations_iff]
  refine ⟨fun ⟨a,⟨r⟩⟩ => mem_essImage_of_retract
    (Functor.FullyFaithful.ofFullyFaithful F) r, ?_⟩
  rintro ⟨a,⟨e⟩⟩
  exact ⟨a,⟨⟨e.inv,e.hom,e.inv_hom_id⟩⟩⟩

end CatLib
