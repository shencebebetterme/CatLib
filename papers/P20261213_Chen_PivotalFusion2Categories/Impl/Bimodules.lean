/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Modules.WeakRestriction
public import CatLib.TwoCategory.Modules.Relative.Pivotal
public import CatLib.TwoCategory.StateSum.Pivotal.RibbonSpherical
public import CatLib.TwoCategory.StateSum.Pivotal.Automatic
public import CatLib.FusionCategory.Center.PivotalObstruction

/-! # The free bimodule

Quan Chen, [Hexagon 2612.01769v1](https://hexagonmath.org/pdf/2612.01769v1), §3.
The direct model `Bimodules` uses the relative Deligne tensor with its
weak associativity and unit constraints. We also give versions for the
enveloping presentation `BimCat` and its strict models.

In CatLib the composite `f ≫ g` applies `f` first. For the model by left
modules over `C ⊠ Cᴹᵒᵖ`, right tensoring on the regular module therefore
identifies the first factor with a full tensor subcategory of its loops.
-/

@[expose] public section
noncomputable section
namespace CatLib.Chen
open CategoryTheory Bicategory TwoCategory TwoCategory.StateSum TwoCategory.Gray FusionCenter

variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]

/-- Theorem A.1 using the two commuting actions on a bimodule. -/
theorem theorem_A_1 {P : Planar (Bimodules ℂ C)} (c : Compatible P) :
    AdmitsPivotalStructure C :=
  ⟨Bimodules.pivot ℂ C c⟩

/-- Theorem A.2 for the relative Deligne tensor with regular unit.
Only the restriction of the pivotal structure to open loop diagrams
is needed. The induced pivotal structure on C is trace-spherical. -/
theorem theorem_A_2
    (p : LoopPivotal (Bimodules.monoidal ℂ C).tensor (Bimodules.monoidal ℂ C).unit) :
    AdmitsSphericalStructure C :=
  Bimodules.spherical ℂ C p

/-- The contrapositive of A.2 for the same tensor. -/
theorem theorem_A_2_obstruction (h : ¬ AdmitsSphericalStructure C) :
    IsEmpty (LoopPivotal (Bimodules.tensor ℂ C) (Bimodules.unit ℂ C)) :=
  ⟨fun p => h (theorem_A_2 C p)⟩

/-- Theorem A, first implication. A compatible planar structure on
`Bim(C)` gives a pivotal structure on `C`. -/
theorem theorem_A_planar {P : Planar (BimCat ℂ C)} (c : Compatible P) :
    AdmitsPivotalStructure C :=
  ⟨BimCat.pivot ℂ C c⟩

/-- Theorem A.2 at the free bimodule. It suffices to turn loops through
one cap, even when the partial tensor pseudofunctors are weak. -/
theorem theorem_A_weak {P : Planar (BimCat ℂ C)} {R L : BimCat ℂ C ⥤ᵖ BimCat ℂ C}
    {D I : BimCat ℂ C} {p : L.obj D = R.obj (BimCat.free ℂ C)}
    {e : R.obj (BimCat.free ℂ C) ⟶ I} (c : Compatible P)
    (t : LoopTurn P R L (BimCat.free ℂ C) D p e) (sR : Preserves P R)
    (sL : Preserves P L) (b : (LoopTurn.cap R (BimCat.free ℂ C) rfl e).IsEquivalence) :
    AdmitsSphericalStructure C :=
  BimCat.spherical_of_loopTurn ℂ C c t sR sL b

/-- Theorem A.2. The open pivotal laws force a spherical pivot on C.
Simplicity is used at the free bimodule alone. -/
theorem theorem_A_pivotal {G : MonoidStructure (BimCat ℂ C)}
    (lin : TensorLinear ℂ G) {S : Surface G} (p : S.PivotalData) :
    AdmitsSphericalStructure C :=
  BimCat.spherical_of_twistCancellation ℂ C lin (p.mates.ribbon_iff.mp p.ribbon)

/-- The same implication in a biequivalent strict presentation. -/
theorem theorem_A_presentation {B : Type*} [Bicategory B] [Bicategory.Strict B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear ℂ (X ⟶ Y)]
    [LocallyFiniteSemisimple ℂ B] (e : Biequivalence (BimCat ℂ C) B)
    {G : MonoidStructure B} (lin : TensorLinear ℂ G)
    {S : Surface G} (p : S.PivotalData) : AdmitsSphericalStructure C :=
  BimCat.spherical_of_twistCancellation_of_biequivalence ℂ C e lin
    (p.mates.ribbon_iff.mp p.ribbon)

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
    {G : MonoidStructure (BimCat ℂ C)} (lin : TensorLinear ℂ G)
    (S : Surface G) : IsEmpty S.PivotalData :=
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
