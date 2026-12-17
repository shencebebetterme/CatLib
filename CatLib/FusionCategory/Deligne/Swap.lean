/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:20:05 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.BraidedLift
public import CatLib.FusionCategory.Deligne.Factors

/-! # Exchanging the factors of a braided Deligne product -/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false
section Swap
variable (C D : Type*) [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- Swapping factors takes the componentwise tensor product to itself. -/
instance : (CategoryTheory.Prod.swap C D).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun _ _ => Iso.refl _
  μIso_hom_natural_left := fun f Y => by apply Prod.ext <;> simp [CategoryTheory.Prod.swap]
  μIso_hom_natural_right := fun X f => by apply Prod.ext <;> simp [CategoryTheory.Prod.swap]
  associativity := fun X Y Z => by apply Prod.ext <;> simp [CategoryTheory.Prod.swap]
  left_unitality := fun X => by apply Prod.ext <;> simp [CategoryTheory.Prod.swap]
  right_unitality := fun X => by apply Prod.ext <;> simp [CategoryTheory.Prod.swap] }

instance [BraidedCategory C] [BraidedCategory D] : (CategoryTheory.Prod.swap C D).Braided where
  braided X Y := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp,Category.comp_id]
    rfl

end Swap
namespace DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory productBraiding
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1))
  [Category.{u} C] [Category.{u} D] [BraidedFusionCategory k C] [BraidedFusionCategory k D]

/-- The canonical linear braided equivalence `C ⊠ D ≃ D ⊠ C`. -/
def braidedSwap : LinearBraidedEquivalence k (FusionProduct k C D) (FusionProduct k D C) := by
  let L := ofFusion k C D
  let R := ofFusion k D C
  let H : RightExactBilinearFunctor k C D (FusionProduct k D C) :=
    ⟨CategoryTheory.Prod.swap C D ⋙ R.tensor.obj, (fun Y => R.tensor.property.2 Y), (fun X => R.tensor.property.1 X)⟩
  let c := labelEquiv k C
  let d := labelEquiv k D
  let sc := split_of_isAlgClosed C k
  let sd := split_of_isAlgClosed D k
  let hc := IsMultifusionCategory.semisimple (C := C) (k := k)
  let hd := IsMultifusionCategory.semisimple (C := D) (k := k)
  let e := (Equiv.prodComm _ _).trans (simpleEquiv d c sd sc hd hc R)
  let : (L.lift H).obj.IsEquivalence := L.isEquivalence_lift_of_simplePairs H c d sc sd
    (split_of_isAlgClosed _ k) hc hd (IsMultifusionCategory.semisimple (k := k)) e
    (fun i j => (simpleEquivRepIso d c sd sc hd hc R (j,i)).symm)
  let : H.obj.Braided := inferInstanceAs (CategoryTheory.Prod.swap C D ⋙ (ofFusion k D C).tensor.obj).Braided
  exact { equiv := (L.lift H).obj.asEquivalence
          braided := braidedLift H
          additive := rightExactFunctor_le_additiveFunctor _ _ _ (L.lift H).property.1
          linear := (L.lift H).property.2 }

end DeligneTensorProduct
end CatLib
