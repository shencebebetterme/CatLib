/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:45:45 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.GradedRecognition
public import CatLib.Models.TambaraYamagami.MarkedClassification
public import CatLib.Models.TambaraYamagami.Relabel
public import CatLib.Models.TambaraYamagami.Spherical
public import CatLib.Models.TambaraYamagami.CategoricalDimension
public import CatLib.Models.TambaraYamagami.Cyclic
public import CatLib.Models.TambaraYamagami.Lens.Equivalence

/-! # Tambara–Yamagami fusion categories

`TambaraYamagami.classification` reconstructs a category from the fusion rules
and `TambaraYamagami.equivalent_iff` classifies the models up to linear
monoidal equivalence. See `results.TambaraYamagami` for the intermediate results.
-/
