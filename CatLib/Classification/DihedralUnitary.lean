/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:26:37 +08:00
-/
module

public import CatLib.Models.Dihedral.Unitary
public import CatLib.Models.RepS3.TensorClassification
public import CatLib.Models.RepD10.TensorClassification
public import CatLib.Models.RepD14.TensorClassification

/-! # Unitarity of all the dihedral tensor classes of ranks three through five

The same squared lengths work on the entire parameter space, including
the classes with no braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedHilbert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace RepS3
open Symbols

theorem weighted : Dihedral.Symbols.Weighted numerator invNumerator := by decide +kernel

theorem TensorModel.unitary (z : Phase) : Nonempty (UnitaryModel (TensorModel z)) := by
  let p := TensorModel.presentation z
  exact Dihedral.Symbols.unitary_of_weighted
    (A := numerator) (B := invNumerator) p.basis p.unital p.generates p.assoc
    (coherent z.property) z.property weighted (by decide) (by decide +kernel) (by decide +kernel)

theorem Marking.unitary {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C) :
    Nonempty (UnitaryModel C) :=
  Q.tensor.symm.unitaryModel (TensorModel.unitary Q.parameter)

end RepS3

namespace RepD10
open Symbols

theorem weighted : Dihedral.Symbols.Weighted numerator invNumerator := by decide +kernel

theorem TensorModel.unitary (z : Root) : Nonempty (UnitaryModel (TensorModel z)) := by
  let p := TensorModel.presentation z
  exact Dihedral.Symbols.unitary_of_weighted
    (A := numerator) (B := invNumerator) p.basis p.unital p.generates p.assoc
    (coherent z.property) z.property weighted (by decide) (by decide +kernel) (by decide +kernel)

theorem Marking.unitary {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C) :
    Nonempty (UnitaryModel C) :=
  Q.tensor.symm.unitaryModel (TensorModel.unitary Q.parameter)

end RepD10

namespace RepD14
open Symbols

theorem weighted : Dihedral.Symbols.Weighted numerator invNumerator := by decide +kernel

theorem TensorModel.unitary (z : Root) : Nonempty (UnitaryModel (TensorModel z)) := by
  let p := TensorModel.presentation z
  exact Dihedral.Symbols.unitary_of_weighted
    (A := numerator) (B := invNumerator) p.basis p.unital p.generates p.assoc
    (coherent z.property) z.property weighted (by decide) (by decide +kernel) (by decide +kernel)

theorem Marking.unitary {C : Type*} [Category* C] [FusionCategory ℂ C] (Q : Marking C) :
    Nonempty (UnitaryModel C) :=
  Q.tensor.symm.unitaryModel (TensorModel.unitary Q.parameter)

end RepD14

end CatLib
