/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:02:36 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.MultiplicityFree
public import CatLib.TensorCategory.Condensation.SchurScalar
public import CatLib.TensorCategory.Condensation.FiniteModules

/-! # Detecting the Schur commutativity condition on simple objects -/

@[expose] public section
namespace CatLib.QuantumSchur
open CategoryTheory

theorem commuting_of_finrank_le_one {C : Type*} [Category* C] [FusionCategory ℂ C]
    (A : C) (h : ∀ i : SimpleClass C, Module.finrank ℂ (i.rep ⟶ A) ≤ 1) :
    Commuting A :=
  Semisimple.commuting_endomorphisms_of_finrank_le_one ℂ A
    (IsMultifusionCategory.semisimple (k := ℂ) A) h

end CatLib.QuantumSchur
