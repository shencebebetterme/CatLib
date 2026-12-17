/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 16:08:04 +08:00
-/
import CatLib.TensorCategory.Pivotal.Character
import CatLib.FusionCategory.Center.CharacterProjector

/-! # Pivotal dimension without a semisimplicity assumption -/

open CategoryTheory MonoidalCategory CatLib

variable (k : Type*) [Field k] {C : Type*} [Category* C]

example [TensorCategory k C] (p : PivotalStructure C) (X : C) :
    p.character k (GrothendieckRing.of X) =
      (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (p.dim X) :=
  p.character_of k X

example [FiniteTensorCategory k C] (p : PivotalStructure C) (X : C) :
    IsIntegral ℤ ((TensorCategory.unitEndEquiv (C := C) (k := k)).symm (p.dim X)) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  exact p.dim_isIntegral k X

example [IsAlgClosed k] [TensorCategory k C] (p : PivotalStructure C) :
    p.IsTraceSpherical ↔ p.IsSpherical :=
  p.isTraceSpherical_iff_of_locallyFinite k

-- The formal-codegree API computes the same character in a fusion category.
example [IsAlgClosed k] [FusionCategory k C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) :
    p.character k = CharacterProjector.pivotalCharacterOver k p := by
  rfl

#print axioms PivotalStructure.dim_unit
#print axioms PivotalStructure.dim_tensor
#print axioms PivotalStructure.character
#print axioms PivotalStructure.character_of
#print axioms PivotalStructure.dim_isIntegral
#print axioms PivotalStructure.rightTrace_cyclic
#print axioms PivotalStructure.isTraceSpherical_of_locallyFinite
#print axioms PivotalStructure.isTraceSpherical_iff_of_locallyFinite
