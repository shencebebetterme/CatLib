module

public import CatLib.TensorCategory.Module.Basic
public import CatLib.TensorCategory.Module.AlgebraObjects
public import CatLib.TensorCategory.Braided.Twist
public import CatLib.GroupTheory.PreMetricForm
public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-! # Module actions and double braiding

This compatibility import retains the original public API. Use
`CatLib.TensorCategory.Module.Basic` for actions and internal Homs,
`CatLib.TensorCategory.Module.AlgebraObjects` for actions M ⊗ A ⟶ M,
`CatLib.TensorCategory.Braided.Twist` for twists and central structures,
and `CatLib.GroupTheory.PreMetricForm` for pre-metric groups.
-/
