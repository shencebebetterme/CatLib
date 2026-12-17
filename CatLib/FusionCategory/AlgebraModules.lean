/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:43:01 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.FusionCategory.AlgebraModuleSemisimplicity
public import CatLib.FusionCategory.Dimension.AlgebraModules
public import CatLib.FusionCategory.ModuleIndecomposable
public import CatLib.FusionCategory.SimpleModuleGenerator
public import CatLib.TensorCategory.Module.AlgebraMorita
public import CatLib.TensorCategory.Module.FusionInternalHom

/-! # Right modules in a fusion category

Import this file for the theory of `C_A` as a left `C`-module category
for any algebra `A`. There is no braiding or commutativity hypothesis.
For the construction alone, import `CatLib.TensorCategory.Module.InternalRightModules`.
For the tensor product of right modules over a commutative algebra in a
braided category, see `CatLib.TensorCategory.Condensation.ModuleTensor`.
-/
