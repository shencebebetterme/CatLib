/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:34:46 +08:00
-/
import CatLib.CategoryTheory.Monoidal.FreeRigid.IsotopyClasses

/-! # Free rigid categories and planar isotopy -/

open CategoryTheory CatLib.Autonomous

noncomputable example {S : Signature} (X Y : WordCat.Obj S.wordSig) :
    Quotient (Diagram.isotopySetoid X Y) ≃ (X ⟶ Y) :=
  Diagram.isotopyEquivHom X Y

#print axioms CatLib.Autonomous.diagrams_modulo_isotopy_free
#print axioms CatLib.Autonomous.Diagram.isotopyEquivHom
#print axioms CatLib.Autonomous.Diagram.read_comp
#print axioms CatLib.Autonomous.Diagram.read_tensor
