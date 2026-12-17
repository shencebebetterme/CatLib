/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:30:50 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.GaugeDimension
public import CatLib.TensorCategory.Crossed.NeutralCenter
public import CatLib.FusionCategory.MugerDoubleCentralizer

/-! # Nondegeneracy of gauging

Let `D = Cᴳ` and let `E ⊆ D` be its canonical representation subcategory.
The two obstructions to nondegeneracy are measured by `E ⊓ D'` and
`E'' = E ⊔ D'`, respectively. Faithfulness makes the first trivial, and
nondegeneracy of `C₁` makes the second equal to `E`. Together these are
equivalent to `D' = Vec`.

Reference: Drinfeld, Gelaki, Nikshych and Ostrik, *On braided fusion
categories*, Proposition 4.56.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical
namespace CatLib.CrossedBraiding

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [Group G]
  {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
  [CategoricalGroupAction G C] [TensorGroupAction k G C]
  [CharZero k] {γ : FusionGrading k C G} (B : CrossedBraiding γ)

/-- DGNO, Proposition 4.56(iii). Adjoining the canonical representation
subcategory to the gauged Müger center gives precisely the equivariant
objects with transparent neutral carrier, `E ⊔ D' = (C₁')ᴳ`. -/
theorem gauged_mugerCenter_sup_iff [Fintype G] (Y : EquivariantObject G C) :
    letI := B.gaugedFusion
    letI := B.neutralBraided
    (EquivariantObject.unitClasses k G C ⊔
      (⊤ : ClosedSimpleClasses k (EquivariantObject G C)).centralizer).property Y ↔
      ∃ hy : γ.component k C 1 Y.obj, braidedCentralizer (⊤ : ObjectProperty (γ.Component 1))
        (⟨Y.obj,hy⟩ : γ.Component 1) := by
  let := B.gaugedFusion
  let := SimpleClass.fintype k (EquivariantObject G C)
  rw [← ClosedSimpleClasses.doubleCentralizer, B.centralizer_unitClasses]
  exact B.centralizes_neutral_iff Y

/-- A finite-group gauging is nondegenerate iff every degree occurs and
the neutral braided fusion category is nondegenerate. -/
theorem gauging_nondegenerate_iff [Finite G] :
    letI := B.gauging
    letI := B.neutralBraided
    IsMugerNondegenerate (EquivariantObject G C) ↔
      γ.IsFaithful ∧ IsMugerNondegenerate (γ.Component 1) := by
  let := Fintype.ofFinite G
  let := B.gaugedFusion
  let := SimpleClass.fintype k (EquivariantObject G C)
  rw [B.faithful_iff_inf_mugerCenter, B.neutral_nondegenerate_iff,
    ← B.centralizer_unitClasses, ClosedSimpleClasses.doubleCentralizer,
    isMugerNondegenerate_iff_centralizer_top k]
  constructor
  · intro h
    rw [h]
    exact ⟨inf_eq_right.mpr (ClosedSimpleClasses.trivial_le _),
      sup_eq_left.mpr (ClosedSimpleClasses.trivial_le _)⟩
  · rintro ⟨meet, join⟩
    rwa [inf_eq_right.mpr (sup_eq_left.mp join)] at meet

end CatLib.CrossedBraiding
