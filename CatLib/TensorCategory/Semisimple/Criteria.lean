/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.SemisimpleLength
public import CatLib.CategoryTheory.Semisimple.Schur

/-! # Decomposition and Schur's lemma in a multifusion category -/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]

theorem IsMultifusionCategory.schur [IsMultifusionCategory k C] :
    HasSchurDecomposition C :=
  HasSchurDecomposition.ofAbelian (IsMultifusionCategory.semisimple (k := k))

end CatLib
