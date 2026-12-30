/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:30:27 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalTransport
public import CatLib.FusionCategory.Equivalence
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.BraidedAutoequivalence
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport

/-! # Matching Hom universes of braided fusion categories

The tensor unit witnesses smallness of the ground field in the Hom
universe of any tensor category over that field. A braided fusion
category can be presented in that universe without changing the
universe of its objects.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
open scoped CatLib.LinearTransport
set_option backward.isDefEq.respectTransparency false
universe v u

/-- The scalar field fits in the universe of morphisms. -/
theorem TensorCategory.small_field (k : Type*) [Field k] (C : Type*) [Category.{v} C]
    [TensorCategory k C] : Small.{v} k :=
  Small.mk' (TensorCategory.unitEndEquiv (C := C) (k := k)).toEquiv

/-- Choose the Hom universe whenever it contains a copy of the field. -/
theorem BraidedFusionCategory.exists_model_with_homs (k : Type*) [Field k] [Small.{v} k]
    (D : Type u) [Category* D] [FusionCategory k D] [BraidedCategory D] :
    ∃ (B : Type u) (_ : Category.{v} B) (_ : BraidedFusionCategory k B),
      Nonempty (LinearBraidedEquivalence k D B) := by
  let : LocallySmall.{v} D :=
    ⟨fun X Y => small_map (Module.finBasis k (X ⟶ Y)).equivFun.toEquiv⟩
  let e := Monoidal.equivalenceTransported (ShrinkHoms.equivalence.{v} D)
  let := FusionCategory.ofMonoidalEquivalence k e.symm
  exact ⟨_,inferInstance,BraidedFusionCategory.ofExisting k _,⟨{ equiv := e }⟩⟩

end CatLib
