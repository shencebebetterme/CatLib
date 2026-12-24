/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 13:29:43 +08:00
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-! # Kernels and splittings in the heart

For any t-structure, truncating a cone on a morphism of the heart
at degrees `-1` and `0` exhibits the shifted kernel and the cokernel.
Only the final assertion on abelianity uses the octahedral axiom.
-/

@[expose] public section
noncomputable section
namespace CatLib.TStructure

open CategoryTheory Category Limits Pretriangulated Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)
  {H : Type*} [Category* H] [Preadditive H] [t.Heart H]

/-- There are no morphisms into a negative shift of a heart object,
from another object of the heart. -/
theorem heart_negative ⦃X Y : H⦄ ⦃n : ℤ⦄
    (f : t.ιHeart.obj X ⟶ (t.ιHeart.obj Y)⟦n⟧) (hn : n < 0) : f = 0 := by
  have := t.isGE_shift (t.ιHeart.obj Y) 0 n (-n)
  exact t.zero f 0 (-n)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A cone on a map in the heart fits into a distinguished triangle
`K⟦1⟧ ⟶ cone ⟶ Q ⟶ K⟦1⟧⟦1⟧` with `K` and `Q` in the heart. -/
theorem heart_admissible {X Y : H} (f : X ⟶ Y) :
    AbelianSubcategory.admissibleMorphism t.ιHeart f := by
  intro Z g h hT
  have hZ₁ : t.IsLE Z 0 :=
    t.isLE₂ _ (rot_of_distTriang _ hT) 0 (by dsimp; infer_instance)
      (by
        dsimp
        have := t.isLE_shift (t.ιHeart.obj X) 0 1 (-1)
        exact t.isLE_of_le _ (-1) 0)
  have hZ₂ : t.IsGE Z (-1) :=
    t.isGE₂ _ (rot_of_distTriang _ hT) (-1)
      (by dsimp; exact t.isGE_of_ge _ (-1) 0) (t.isGE_shift (t.ιHeart.obj X) 0 1 (-1))
  let L := (t.truncLE (-1)).obj Z
  let R := (t.truncGT (-1)).obj Z
  have hL' : t.IsGE L (-1) := by
    have := t.isGE_truncGT_obj Z (-1) 0
    have := t.isGE_shift R 0 (-1) 1
    exact t.isGE₂ _ (inv_rot_of_distTriang _ (t.triangleLEGT_distinguished (-1) Z))
      (-1) (t.isGE_of_ge (R⟦(-1 : ℤ)⟧) (-1) 1) hZ₂
  have hR' : t.IsLE R 0 := by
    have := t.isLE_shift L (-1) 1 (-2)
    exact t.isLE₂ _ (rot_of_distTriang _ (t.triangleLEGT_distinguished (-1) Z))
      0 hZ₁ (t.isLE_of_le (L⟦(1 : ℤ)⟧) (-2) 0)
  have hL : (t.ιHeart (H := H)).essImage (L⟦(-1 : ℤ)⟧) := by
    rw [t.essImage_ιHeart, t.mem_heart_iff]
    exact ⟨t.isLE_shift L (-1) (-1) 0, t.isGE_shift L (-1) (-1) 0⟩
  have hR : (t.ιHeart (H := H)).essImage R := by
    rw [t.essImage_ιHeart, t.mem_heart_iff]
    exact ⟨hR', t.isGE_truncGT_obj Z (-1) 0⟩
  obtain ⟨K, ⟨e⟩⟩ := hL
  obtain ⟨Q, ⟨d⟩⟩ := hR
  let c : (t.ιHeart.obj K)⟦(1 : ℤ)⟧ ≅ L :=
    (shiftFunctor C (1 : ℤ)).mapIso e ≪≫ (shiftEquiv C (1 : ℤ)).counitIso.app L
  let S := (t.triangleLEGT (-1)).obj Z
  refine ⟨K, Q, c.hom ≫ S.mor₁, S.mor₂ ≫ d.inv, d.hom ≫ S.mor₃ ≫ c.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished S (t.triangleLEGT_distinguished _ Z) _
      (Triangle.isoMk _ _ c (Iso.refl _) d ?_ ?_ ?_)⟩
  · simp
  · simp [S, R]
  · dsimp
    erw [assoc, assoc, ← Functor.map_comp, c.inv_hom_id, (shiftFunctor C (1 : ℤ)).map_id, comp_id]

variable (H)
include t

/-- Idempotents split in the heart, already for a pretriangulated category.
The image of `p` is the kernel of `𝟙 _ - p`. -/
theorem heart_idempotentComplete : IsIdempotentComplete H := by
  rw [Idempotents.isIdempotentComplete_iff_idempotents_have_kernels]
  intro X p _
  exact AbelianSubcategory.hasKernel_of_admissibleMorphism
    (heart_negative t) p (heart_admissible t p)

/-- With the octahedral axiom, the finite-product heart is abelian.
Its kernels and cokernels are the two truncations of a cone. -/
@[instance_reducible]
def abelianHeart [IsTriangulated C] [HasFiniteProducts H] : Abelian H :=
  AbelianSubcategory.abelian t.ιHeart (heart_negative t) (by
    ext X Y f
    exact iff_of_true (heart_admissible t f) trivial)

end CatLib.TStructure
