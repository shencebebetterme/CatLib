/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:43:01 +08:00
-/
module

public import CatLib.Models.GradedVec.PureTensor

/-! # Unit vectors and the convolution unitors

The inverse unitors insert the basis vector 1 of the degree-one fibre of the unit
on the left or right. Degree equalities are explicit so these formulas also apply
after a relabeling of the grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct
universe u
variable {k G : Type u} [Field k] [Monoid G]
attribute [local instance] diagramConvolution
local notation "D" => Discrete G ⥤ ModuleCat k

/-- Identify the fibre of the tensor unit at any degree a = 1 with the ground field k. -/
def unitFiberIso {a : G} (p : a = 1) : (𝟙_ (D)).obj ⟨a⟩ ≅ ModuleCat.of k k :=
  eqToIso (congrArg (fun b : G => (𝟙_ (D)).obj ⟨b⟩) p) ≪≫ convolutionUnitAtOne k G

/-- The canonical basis element of the unit fibre at a = 1. -/
def unitVector {a : G} (p : a = 1) : (𝟙_ (D)).obj ⟨a⟩ := (unitFiberIso p).inv (1 : k)

/-- The inverse left unitor takes x_g to 1 ⊗ x_g in degree g. -/
theorem convolutionLeftUnitor_inv_apply (X : D) {a : G} (p : a = 1) (g : G) (x : X.obj ⟨g⟩) :
    (λ_ X).inv.app ⟨g⟩ x = pureTensor (𝟙_ (D)) X (p ▸ one_mul g) (unitVector p) x := by
  subst a
  classical
  let V := family k G X
  have eq : (λ_ X).inv.app ⟨g⟩ = (GradedObject.Monoidal.leftUnitor V).inv g := by
    change 𝟙 _ ≫ ((whiskerRightIso (Iso.refl _) _ ≪≫ GradedObject.Monoidal.leftUnitor V).inv g) = _
    simp
  rw [eq]
  rfl

/-- The inverse right unitor takes x_g to x_g ⊗ 1 in degree g. -/
theorem convolutionRightUnitor_inv_apply (X : D) {a : G} (p : a = 1) (g : G) (x : X.obj ⟨g⟩) :
    (ρ_ X).inv.app ⟨g⟩ x = pureTensor X (𝟙_ (D)) (p ▸ mul_one g) x (unitVector p) := by
  subst a
  classical
  let V := family k G X
  have eq : (ρ_ X).inv.app ⟨g⟩ = (GradedObject.Monoidal.rightUnitor V).inv g := by
    change 𝟙 _ ≫ ((whiskerLeftIso _ (Iso.refl _) ≪≫ GradedObject.Monoidal.rightUnitor V).inv g) = _
    simp
  rw [eq]
  rfl

end CatLib.GradedVec
