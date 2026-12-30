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

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

namespace RepS3
open Symbols

theorem Presentation.unitary (P : Presentation C) : Nonempty (UnitaryModel C) :=
  weighted.unitary coherent vacuum_numerator P

theorem TensorModel.unitary (z : Phase) : Nonempty (UnitaryModel (TensorModel z)) :=
  Presentation.unitary (TensorModel.presentation z)

theorem Marking.unitary (Q : Marking C) : Nonempty (UnitaryModel C) :=
  Presentation.unitary Q.presentation

end RepS3

namespace RepD10
open Symbols

theorem Presentation.unitary (P : Presentation C) : Nonempty (UnitaryModel C) :=
  weighted.unitary coherent vacuum_numerator P

theorem TensorModel.unitary (z : Root) : Nonempty (UnitaryModel (TensorModel z)) :=
  Presentation.unitary (TensorModel.presentation z)

theorem Marking.unitary (Q : Marking C) : Nonempty (UnitaryModel C) :=
  Presentation.unitary Q.presentation

end RepD10

namespace RepD14
open Symbols

theorem Presentation.unitary (P : Presentation C) : Nonempty (UnitaryModel C) :=
  weighted.unitary coherent vacuum_numerator P

theorem TensorModel.unitary (z : Root) : Nonempty (UnitaryModel (TensorModel z)) :=
  Presentation.unitary (TensorModel.presentation z)

theorem Marking.unitary (Q : Marking C) : Nonempty (UnitaryModel C) :=
  Presentation.unitary Q.presentation

end RepD14

end CatLib
