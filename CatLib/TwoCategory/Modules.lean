/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:18:25 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Generator
public import CatLib.TwoCategory.Modules.Presentation

/-! # The bicategory of finite semisimple modules

* `Modules.Basic` builds the locally linear bicategory `ModCat k C` using
  CatLib's right-exact linear module functors and their transformations.
* `Modules.Adjoints` constructs the strict forgetful pseudofunctor to
  `TwoVect k`, lifts adjunctions, and supplies finite abelian hom categories.
* `Modules.Regular` realizes `C` as the linear monoidal category of loops
  at the regular object, with the diagrammatic composition convention.
* `Modules.Semisimple` proves local finite semisimplicity for multifusion
  `C` over an algebraically closed field of characteristic zero.
* `Modules.Presentation` identifies bicategorical equivalences with module
  equivalences and presents objects by separable algebras.
* `Modules.Generator` constructs 2-condensations from the regular module
  and proves connectedness for fusion `C` in characteristic zero over an
  algebraically closed field.
-/
