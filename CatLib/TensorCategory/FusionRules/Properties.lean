/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.FusionRules.
-/
module
public import CatLib.TensorCategory.FusionRules.Laws
public import CatLib.TensorCategory.SimpleClassInvolution.Properties

@[expose] public section
open CatLib
/-! # Symmetries of the fusion multiplicities -/

open CategoryTheory CategoryTheory.Limits Module MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

section FusionRules

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsMultitensor k C] [HasSimpleBiproducts C]

omit [IsAlgClosed k] [AdmitsMultitensor k C] [HasSimpleBiproducts C] in
/-- In a braided linear monoidal category the fusion multiplicities are symmetric in the two
factors. -/
theorem fusionCoeff_comm [BraidedCategory C] (X Y Z : C) :
    fusionMultiplicity k X Y Z = fusionMultiplicity k Y X Z :=
  finrank_hom_tensor_comm k X Y Z

/-- The unit occurs exactly once in the product of a simple object and a dual of it. -/
theorem fusionCoeff_dual_unit (Y Y' U : C) [Simple Y] [ExactPairing Y Y'] (eU : U ≅ 𝟙_ C) :
    fusionMultiplicity k Y Y' U = 1 := by
  rw [fusionCoeff_congr k (Iso.refl Y) (Iso.refl Y') eU]
  exact finrank_unit_hom_tensor_dual k Y Y'

/-- Frobenius reciprocity for fusion multiplicities in a braided semisimple multitensor
category: `N_{XY}^Z = N_{ZY'}^X` for `X` simple and `Y'` a right dual of `Y`. -/
theorem fusionCoeff_frobenius [BraidedCategory C] (X Y Y' Z : C) [Simple X] [ExactPairing Y Y'] :
    fusionMultiplicity k X Y Z = fusionMultiplicity k Z Y' X :=
  finrank_hom_tensor_eq_finrank_hom_tensor_rightDual k X Y Y' Z

end FusionRules

section Classes

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsMultitensor k C] [HasSimpleBiproducts C]
  (one : SimpleClass C) (dual : SimpleClass C → SimpleClass C) (D : SimpleClass C → C)
  [∀ a : SimpleClass C, ExactPairing a.rep (D a)]

/-- On classes of simple objects: the unit class occurs exactly once in the product of a class
and its dual class. -/
theorem _root_.CatLib.SimpleClass.fusionCoeff_dual_one (hone : Nonempty (one.rep ≅ 𝟙_ C))
    (hdual : ∀ a, Nonempty ((dual a).rep ≅ D a)) (y : SimpleClass C) :
    fusionMultiplicity k y.rep (dual y).rep one.rep = 1 := by
  obtain ⟨e⟩ := hdual y
  obtain ⟨e₁⟩ := hone
  rw [fusionCoeff_congr k (Iso.refl y.rep) e (Iso.refl one.rep)]
  exact fusionCoeff_dual_unit k y.rep (D y) one.rep e₁

/-- On classes of simple objects of a braided category: Frobenius reciprocity
`N_{xy}^z = N_{z ȳ}^x`. -/
theorem _root_.CatLib.SimpleClass.fusionCoeff_frobenius [BraidedCategory C]
    (hdual : ∀ a, Nonempty ((dual a).rep ≅ D a)) (x y z : SimpleClass C) :
    fusionMultiplicity k x.rep y.rep z.rep = fusionMultiplicity k z.rep (dual y).rep x.rep := by
  obtain ⟨e⟩ := hdual y
  rw [fusionCoeff_congr k (Iso.refl z.rep) e (Iso.refl x.rep)]
  exact CatLib.TensorCategory.fusionCoeff_frobenius k x.rep y.rep (D y) z.rep

end Classes

section Labels

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- In a fusion category over an algebraically closed field, the unit class occurs exactly
once in the product of a class of simple objects and its dual class: `N_{y ȳ}^1 = 1`. -/
theorem _root_.CatLib.SimpleClass.fusionCoeff_dual_unit [AdmitsFusion k C] (y : SimpleClass C) :
    fusionMultiplicity k y.rep (SimpleClass.dual k y).rep (SimpleClass.unit C k).rep = 1 := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  let _ := AdmitsMultitensor.rigidCategory k C
  exact SimpleClass.fusionCoeff_dual_one k (SimpleClass.unit C k) (SimpleClass.dual k)
    (fun a : SimpleClass C => ((a.rep)ᘁ : C)) (SimpleClass.nonempty_unit_out_iso k)
    (fun a => SimpleClass.nonempty_dual_out_iso k a _) y

/-- In a braided fusion category over an algebraically closed field, Frobenius reciprocity on
classes of simple objects: `N_{xy}^z = N_{z ȳ}^x`. -/
theorem _root_.CatLib.SimpleClass.fusionCoeff_dual_frobenius [BraidedCategory C] [AdmitsFusion k C]
    (x y z : SimpleClass C) :
    fusionMultiplicity k x.rep y.rep z.rep = fusionMultiplicity k z.rep (SimpleClass.dual k y).rep x.rep := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  let _ := AdmitsMultitensor.rigidCategory k C
  exact SimpleClass.fusionCoeff_frobenius k (SimpleClass.dual k)
    (fun a : SimpleClass C => ((a.rep)ᘁ : C)) (fun a => SimpleClass.nonempty_dual_out_iso k a _)
    x y z

end Labels

end CatLib.TensorCategory
