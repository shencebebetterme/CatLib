/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:34:22 +08:00
-/
module

import CatLib.RepresentationTheory.PartitionDiagram.BraidedInterpolation

noncomputable section
open CategoryTheory CatLib.PartitionDiagram

variable (k : Type) [Field k] (n : ℕ)
example (t : k) : SymmetricCategory (DeligneRep t) := inferInstance
example (t : k) : MonoidalLinear k (DeligneRep t) := inferInstance
example (t : k) : (rows t).Braided := by unfold rows; infer_instance
example : (interpolate k n).Braided := inferInstance
example : (interpolate k n).Additive := inferInstance
example : ¬ (interpolate k n).Faithful := interpolate_not_faithful k n

#print axioms CatLib.KaroubiTensor.restrictIso
#print axioms CatLib.KaroubiTensor.inclusionIso
#print axioms CatLib.KaroubiTensor.tensorIso
#print axioms CatLib.AdditiveEnvelope.completeBraided
#print axioms combineIso
#print axioms evaluate_parallel
#print axioms tensor_natural
#print axioms specializeMonoidal
#print axioms specializeBraided
#print axioms interpolateBraided
