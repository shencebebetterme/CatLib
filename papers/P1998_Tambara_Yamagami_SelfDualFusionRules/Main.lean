/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.GradedRecognition
public import CatLib.Models.TambaraYamagami.MarkedClassification
public import CatLib.Models.TambaraYamagami.Relabel
public import CatLib.Models.TambaraYamagami.Spherical

/-! # Tensor Categories with Fusion Rules of Self-Duality for Finite Abelian Groups

Daisuke Tambara and Shigeru Yamagami (1998). [Source](https://doi.org/10.1006/jabr.1998.7558)

Recover the bicharacter and scalar from self-duality fusion rules and classify tensor equivalences.

[Paper 31 · scope and proofs](../../docs/papers/Fusion.md#p31)
-/

open CatLib

-- The group of labels is abelian. The equivalence recovers the
-- tensor category, and the ambiguity is exactly an isometry of parameters.
#check TambaraYamagami.add_comm_of_fusion
#check TambaraYamagami.classification_of_split
#check TambaraYamagami.classification_of_grading
#check TambaraYamagami.classification_with_group
#check TambaraYamagami.equivalent_iff
#check TambaraYamagami.equivalent_of_presentations_iff
#check TambaraYamagami.exists_parity_grading
#check TambaraYamagami.exists_spherical_dimension

-- Keeping each simple label fixed retains the complete parameter pair.
#check TambaraYamagami.markedEquiv
#check TambaraYamagami.nonempty_categorification_iff
#check TambaraYamagami.categorification_classification
