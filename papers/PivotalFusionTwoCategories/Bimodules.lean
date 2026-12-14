module

public import CatLib.TwoCategory.Modules.Enveloping
public import CatLib.TwoCategory.StateSum.Pivotal.Automatic
public import CatLib.FusionCategory.Center.PivotalObstruction

/-! # The free bimodule

Quan Chen, [Hexagon 2612.01769v1](https://hexagonmath.org/pdf/2612.01769v1), §3.
In CatLib the composite `f ≫ g` applies `f` first. For the model by left
modules over `C ⊠ Cᴹᵒᵖ`, right tensoring on the regular module therefore
identifies the first factor with a full tensor subcategory of its loops.
-/

@[expose] public section
noncomputable section
namespace CatLib.Chen
open CategoryTheory TwoCategory TwoCategory.StateSum TwoCategory.Gray FusionCenter

variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]

/-- Theorem A, first implication. A compatible planar structure on
`Bim(C)` gives a pivotal structure on `C`. -/
theorem theorem_A_planar {P : Planar (BimCat ℂ C)} (c : Compatible P) :
    AdmitsPivotalStructure C :=
  ⟨BimCat.pivot ℂ C c⟩

/-- Theorem A, second implication. This applies to any linear Gray tensor
on the bimodule bicategory with simple unit and pivotal trace data. -/
theorem theorem_A_pivotal {G : MonoidStructure (BimCat ℂ C)} [SimpleObject G.unit]
    (lin : TensorLinear ℂ G) {S : Surface G} (t : S.PivotalTraceData) :
    AdmitsSphericalStructure C :=
  BimCat.spherical ℂ C lin t.circular

/-- The same implication in a biequivalent strict presentation. Only
circularity, not the tensor laws on folds, is needed for the restriction. -/
theorem theorem_A_presentation {B : Type*} [Bicategory B] [Bicategory.Strict B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear ℂ (X ⟶ Y)]
    [LocallyFiniteSemisimple ℂ B] (e : Biequivalence (BimCat ℂ C) B)
    {G : MonoidStructure B} [SimpleObject G.unit] (lin : TensorLinear ℂ G)
    {S : Surface G} (c : S.Circular) : AdmitsSphericalStructure C :=
  BimCat.spherical_of_biequivalence ℂ C e lin c

/-- The obstruction in Theorem A given the nonpivotal input of LWZ
Theorem 2.1. This records connectedness and the finiteness properties
proved here for the underlying bicategory. -/
theorem theorem_A_obstruction (h : ¬ AdmitsPivotalStructure C) :
    Connected (BimCat ℂ C) ∧ FinitePresemisimple ℂ (BimCat ℂ C) ∧
      ¬ ∃ P : Planar (BimCat ℂ C), Nonempty (Compatible P) := by
  refine ⟨BimCat.connected ℂ C, BimCat.finitePresemisimple ℂ C, ?_⟩
  rintro ⟨P,⟨c⟩⟩
  exact h (theorem_A_planar C c)

/-- The second obstruction at the end of the proof of Theorem A. -/
theorem no_pivotal_of_no_spherical (h : ¬ AdmitsSphericalStructure C)
    {G : MonoidStructure (BimCat ℂ C)} [SimpleObject G.unit] (lin : TensorLinear ℂ G)
    (S : Surface G) : IsEmpty S.PivotalTraceData :=
  ⟨fun t => h (theorem_A_pivotal C lin t)⟩

variable {C} {D : Type*} [Category* D] [FusionCategory ℂ D] [BraidedCategory D]

/-- A sufficient condition for the counterexample, using the reverse
center convention of Lin–Wang–Zheng. The equivalence and the charge
computation for their particular WZW model remain inputs. -/
theorem theorem_A_of_charge
    (E : letI := reverseBraiding (Center C)
         LinearBraidedEquivalence ℂ (Center C) D)
    (charge : ∀ j : PivotalStructure D, pivotalCentralCharge j ≠ 1) :
    Connected (BimCat ℂ C) ∧ FinitePresemisimple ℂ (BimCat ℂ C) ∧
      ¬ ∃ P : Planar (BimCat ℂ C), Nonempty (Compatible P) :=
  theorem_A_obstruction C fun ⟨p⟩ => (no_pivot_of_reverse_center_charge E charge).false p

end CatLib.Chen
