/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:57:53 +08:00
-/
module

public import CatLib.Modular.Basic
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.TensorStructure

/-! # Categorification of a modular datum -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

/-- A realization of `D` in a braided fusion category `C` (§8.17.3). Its simple labels
and Grothendieck ring realize the based ring from §4.10. The ribbon structure has
exactly the prescribed S-matrix and inverse T-eigenvalues on those simple labels. -/
structure ModularDatum.Categorification (D : ModularDatum k I) (C : Type*) [Category* C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsFusionCategory k C] [BraidedCategory C]
    extends CatLib.Categorification D.based k C where
  /-- The ribbon structure whose invariants realize the datum. -/
  ribbon : RibbonStructure C
  /-- Its ribbon S-matrix is nonsingular. -/
  modular : ribbon.IsModular k
  /-- The S-matrices agree under the bijection of simple labels. -/
  sMatrix_eq (i j : I) : ribbon.sMatrix k (indices i) (indices j) = D.S i j
  /-- The twist acts on the representative of label `i` by `T(i)⁻¹`. -/
  twist_eq (i : I) : ribbon.θ.hom.app (indices i).rep = (↑(D.T i)⁻¹ : k) • 𝟙 (indices i).rep

/-- A categorification witness selects a modular fusion category on the specified
ambient tensor product, duals and braiding. Its matrix and twists are given by
`sMatrix_eq` and `twist_eq` above. -/
noncomputable def ModularDatum.Categorification.modularFusionCategory
    {D : ModularDatum k I} {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
    [BraidedCategory C] (Q : D.Categorification C) : ModularFusionCategory k C := by
  letI := FusionCategory.ofExisting k C
  letI := BraidedFusionCategory.ofExisting k C
  letI := PremodularCategory.ofRibbon k Q.ribbon
  exact ModularFusionCategory.ofModular k Q.modular

end CatLib
