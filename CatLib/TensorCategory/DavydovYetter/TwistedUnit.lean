/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:29:50 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ActionIdentity
public import CatLib.TensorCategory.DavydovYetter.NaturalOne
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # An obstruction from tensor automorphisms of the functor

A tensor automorphism puts a relative half-braiding on the tensor
unit. At this coefficient the degree-one intertwining condition is
ordinary commutation of natural transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

variable [MonoidalCategory C] [F.Monoidal]
  (a : F ≅ F) [a.hom.IsMonoidal]

/-- The tensor unit with its half-braiding modified by a tensor automorphism. -/
def twistedUnit : RelativeCenter F :=
  ⟨𝟙_ D, {
    β X := λ_ _ ≪≫ a.app X ≪≫ (ρ_ _).symm
    naturality := by
      intro X Y f
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, leftUnitor_naturality_assoc,
        assoc, a.hom.naturality_assoc, ← rightUnitor_inv_naturality]
    monoidal := by
      intro X Y
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, leftUnitor_naturality_assoc,
        CategoryTheory.Functor.Monoidal.μIso_hom, NatTrans.IsMonoidal.tensor_assoc,
        MonoidalCategory.tensorHom_def]
      monoidal }⟩

theorem wordCross_twistedUnit (X : C) (u : Word C 0) :
    (wordCross (twistedUnit a) (n := 1) (X, u)).hom =
      (λ_ (𝟙_ D ⊗ F.obj X)).hom ≫ (𝟙_ D) ◁ a.hom.app X ≫ (ρ_ _).inv := by
  erw [wordCross, pass_succ (n := 0), pass_zero]
  simp only [twistedUnit, RelativeHalfBraiding.crossTests, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  monoidal

variable (k : Type*) [CommRing k]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]

theorem scalarEnd_one (b : F ⟶ F) (X : C) (u : Word C 0) :
    scalarEnd (naturalOne k b).val (X, u) = (𝟙_ D) ◁ b.app X := by
  change ((𝟙_ D) ◁ b.app X ≫ (ρ_ _).inv) ≫ (ρ_ _).hom = _
  rw [assoc, Iso.inv_hom_id, comp_id]

variable [RigidCategory C] [RigidCategory D] (p : HopfDouble.Relative F)

local notation "B" => twistedUnit a

theorem scalarAction_twisted_iff (b : F ⟶ F) :
    (scalarAction k p (B) (B) 0 1 (naturalOne k b) (cochainOne k p (B))).val =
        signedConcat (cochainOne k p (B)).val (beforeCross (B) (naturalOne k b).val) ↔
      a.hom ≫ b = b ≫ a.hom := by
  rw [scalarAction_identity_iff]
  have equiv (X : C) (u : Word C 0) :
      (wordCross (B) (n := 1) (X, u)).hom ≫ scalarEnd (naturalOne k b).val (X, u) ▷ (B).1 =
        (B).1 ◁ scalarEnd (naturalOne k b).val (X, u) ≫ (wordCross (B) (n := 1) (X, u)).hom ↔
      a.hom.app X ≫ b.app X = b.app X ≫ a.hom.app X := by
    erw [wordCross_twistedUnit, scalarEnd_one]
    change ((λ_ _).hom ≫ _ ≫ (ρ_ _).inv) ≫ ((𝟙_ D) ◁ b.app X) ▷ (𝟙_ D) =
      (𝟙_ D) ◁ _ ≫ (λ_ _).hom ≫ _ ↔ _
    rw [assoc, assoc, ← rightUnitor_inv_naturality, leftUnitor_naturality_assoc,
      cancel_epi, ← assoc, ← assoc, cancel_mono, ← whiskerLeft_comp, ← whiskerLeft_comp]
    exact (cancel_mono (λ_ (F.obj X)).hom).symm.trans (by
      rw [leftUnitor_naturality, leftUnitor_naturality, cancel_epi])
  exact ⟨fun h => NatTrans.ext (funext fun X => (equiv X _).mp (h (X, PUnit.unit))),
    fun h ⟨X, u⟩ => (equiv X u).mpr (congr_app h X)⟩

/-- The order of Proposition 4.15 tested at the identity of the indicated
coefficient with a scalar one-cochain. -/
def orderAt (b : F ⟶ F) : Prop :=
  (scalarAction k p (B) (B) 0 1 (naturalOne k b) (cochainOne k p (B))).val =
    signedConcat (cochainOne k p (B)).val (beforeCross (B) (naturalOne k b).val)

/-- Is the printed order valid in all components of bidegree `(1,0)`? -/
def scalarOrder : Prop :=
  ∀ (V : RelativeCenter F) (f : term k (𝟙_ (RelativeCenter F)) (𝟙_ (RelativeCenter F)) 1)
    (g : term k V V 0),
    (scalarAction k p V V 0 1 f g).val = signedConcat g.val (beforeCross V f.val)

theorem orderAt_of_scalarOrder (b : F ⟶ F) (h : scalarOrder k p) : orderAt a k p b :=
  h _ _ _

end CatLib.DavydovYetter.Bar
