/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.ModuleBraided
public import CatLib.TensorCategory.Pivotal.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # Ribbon traces and the modularity test (EGNO §§8.9–8.15) -/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The Drinfeld isomorphism for `X` compares two right duals of `Xᘁ`: the
braided pairing with `X`, and the chosen pairing with `Xᘁᘁ`. Its forward map
uses the book's crossing `c(X,X*)` before evaluation as in (8.30). -/
def drinfeldIso (X : C) [HasRightDual X] [HasRightDual (Xᘁ : C)] : X ≅ ((Xᘁ : C)ᘁ : C) :=
  rightDualIso (BraidedCategory.exactPairing_swap X (Xᘁ : C)) (inferInstance : ExactPairing (Xᘁ : C) ((Xᘁ : C)ᘁ : C))

/-- Expanding the dual comparison inserts the coevaluation of `Xᘁ`, crosses
`X` and its dual, then contracts them, leaving `Xᘁᘁ` (8.30). -/
theorem drinfeldIso_hom (X : C) [HasRightDual X] [HasRightDual (Xᘁ : C)] :
    (drinfeldIso X).hom = (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫
      (β_ X (Xᘁ : C)).hom ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ X (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom := by
  change (ρ_ X).inv ≫ X ◁ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ X ◁ (𝟙 (Xᘁ : C) ▷ ((Xᘁ : C)ᘁ : C)) ≫ (α_ X (Xᘁ : C) ((Xᘁ : C)ᘁ : C)).inv ≫
      ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C)) ▷ ((Xᘁ : C)ᘁ : C) ≫ (λ_ ((Xᘁ : C)ᘁ : C)).hom = _
  simp

/-- For a finite-dimensional Hopf algebra `H/k` the book asks whether iterating
its antipode `2 * dim H` times always gives the identity (Remark 8.9.10). -/
def AntipodeTwiceDimensionQuestion (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : Prop :=
  (HopfAlgebra.antipode k : H → H)^[2 * Module.finrank k H] = id

/-- A ribbon structure is a chosen balancing automorphism compatible with taking
duals; the carrier refers to the existing rigid and braided structures on `C`. -/
structure RibbonStructure (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] extends BraidingTwist C where
  /-- Taking the dual of each twist gives the twist on the dual object. -/
  ribbon : toBraidingTwist.IsRibbon

/-- In a rigid symmetric category `C` the identity twist obeys balancing because the two
successive crossings cancel. Its dual is again the identity. -/
def symmetricRibbon (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [RigidCategory C] : RibbonStructure C where
  θ := Iso.refl _
  tensor X Y := by simp [doubleBraiding]
  ribbon X := by simp

variable [RigidCategory C]

/-- Given the ribbon structure `r`, close the endomorphism `f` using the
pivotal map obtained by composing the twist and the Drinfeld isomorphism. -/
def RibbonStructure.trace (r : RibbonStructure C) {X : C} (f : X ⟶ X) : End (𝟙_ C) :=
  leftQuantumTrace (f ≫ r.θ.hom.app X ≫ (drinfeldIso X).hom)

variable (k : Type*) [Field k] [Abelian C] [Linear k C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- Entry `(i,j)` of the unnormalized S-matrix for the ribbon structure `r`:
take the ribbon trace of the double braiding of the chosen simple representatives,
and identify the resulting endomorphism of the tensor unit with a scalar in `k`. -/
def RibbonStructure.sMatrix (r : RibbonStructure C) : Matrix (SimpleClass C) (SimpleClass C) k :=
  fun i j ↦ (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
    (r.trace (doubleBraiding i.rep j.rep).hom)

/-- A ribbon fusion category is modular when its S-matrix over `k` is nonsingular.
The size of the matrix is the number of isomorphism classes of simple objects. -/
def RibbonStructure.IsModular (r : RibbonStructure C) : Prop := by
  classical
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  exact (r.sMatrix k).det ≠ 0

/-- For the simple labels `I` and their dimensions `d`, this is the Gauss sum
with weight `twist`. Use the inverse twists for the negative Gauss sum. -/
def modularGaussSum {I : Type*} [Fintype I] (twist : I → kˣ) (d : I → k) : k :=
  ∑ i, (twist i : k) * d i ^ 2

/-- In the pointed case every simple has dimension one. The positive Gauss sum
for the pre-metric form `Q` is the ordinary sum of its values (Example 8.15.2). -/
theorem PreMetricForm.pointedGaussSum {G : Type*} [CommGroup G] [Fintype G]
    (Q : PreMetricForm k G) :
    modularGaussSum k Q.q (fun _ ↦ 1) = ∑ g, (Q.q g : k) := by
  simp [modularGaussSum]

end CatLib
