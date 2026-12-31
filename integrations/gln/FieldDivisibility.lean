/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:59:08 +08:00
-/
import integrations.gln.FrobeniusDivisibility
import CatLib.FusionCategory.Frobenius.PivotalDivisibility
import Lean.Util.CollectAxioms

/-! # Theorem 1.1 over an algebraically closed field of characteristic zero

The root statement holds for either square root in the given field.
The pivotal statement includes nonspherical pivotal structures.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open CategoryTheory FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

theorem norm_divisibility_charZero (C : Type*) [Category* C] [FusionCategory k C] :
    Fields.NormDivisibility k C :=
  Fields.of_complex (fun _ _ _ i => (Gln.theorem11_intrinsic i.rep).1) k C

theorem theorem11_charZero {C : Type*} [Category* C] [FusionCategory k C] (X : C) [Simple X] :
    IsIntegral ℤ (TensorCategory.globalDim k C ^ 2 / squaredNorm k X) ∧
    (∀ z : k, z ^ 2 = squaredNorm k X → IsIntegral ℤ (TensorCategory.globalDim k C / z)) ∧
    ∀ p : PivotalStructure C, IsIntegral ℤ (TensorCategory.globalDim k C / pivotalDimension k p X) := by
  have h := Gln.norm_divisibility_charZero k C
  exact ⟨h.simple X, fun _ => h.root X, fun p => h.pivotal p X⟩

open Lean in
run_cmd do
  for name in [``Gln.norm_divisibility_charZero, ``Gln.theorem11_charZero] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
