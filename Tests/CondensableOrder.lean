/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:11:41 +08:00
-/
import CatLib.FusionCategory.CondensableOrder

/-! Standalone clients for the embedding order of Proposition II.11. -/

open CategoryTheory CatLib CatLib.CondensableAlgebraClass

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A B : C} [MonObj A] [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)

-- A comparison of classes gives an actual embedding in the ambient category.
example (h : of ha ≤ of hb) : ∃ f : A ⟶ B, IsMonHom f ∧ Mono f :=
  (of_le_of_iff_embedding ha hb).mp h

variable [IsAlgClosed k]

-- Algebra maps in both directions give an isomorphism of monoid objects.
include ha hb in
example (f : A ⟶ B) (g : B ⟶ A) [IsMonHom f] [IsMonHom g] :
    Nonempty (Mon.mk A ≅ Mon.mk B) := by
  have ab := (of_le_of_iff ha hb).mpr ⟨f, inferInstance⟩
  have ba := (of_le_of_iff hb ha).mpr ⟨g, inferInstance⟩
  exact (of_eq_of_iff ha hb).mp (le_antisymm ab ba)

-- The poset has no comparisons between distinct classes of the same dimension.
example (h : of ha ≤ of hb) (d : fusionFPDim k A = fusionFPDim k B) : of ha = of hb := by
  by_contra ne
  exact (strictMono_fpDim (lt_of_le_of_ne h ne)).ne d

include ha hb in
example (f : A ⟶ B) [IsMonHom f] (d : fusionFPDim k A < fusionFPDim k B) :
    of ha < of hb :=
  (of_lt_of_iff ha hb).mpr ⟨⟨f, inferInstance⟩, d⟩

#print axioms CatLib.IsConnectedEtaleAlgebraObject.isIso_of_fpDim
#print axioms CatLib.CondensableAlgebraClass.instPartialOrder
#print axioms CatLib.CondensableAlgebraClass.of_le_of_iff_embedding
#print axioms CatLib.CondensableAlgebraClass.strictMono_fpDim
