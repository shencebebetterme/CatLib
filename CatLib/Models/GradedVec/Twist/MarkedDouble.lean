/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:08:58 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.MarkedBraiding
public import CatLib.GroupTheory.PicardSubgroup

/-! # Braided center equivalences with the two copies of the grading group marked -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory FusionCenter GradedVec TwistedGradedVec
open scoped Classical IsMulCommutative
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid braid PointedPicard.finiteCharacters
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
universe u
variable {G k : Type u} [CommGroup G] [Field k] [Finite G]
  [IsAlgClosed k] [CharZero k] (a : cocycles G kˣ)
local notation "L" => GradedVec.line k
local notation "Z" => Center (Vec a)

local instance pointedDouble : PointedFusionCategory k (Center (Vec a)) := by
  let := fusionCategory_center k (Vec a)
  let := FusionCategory.ofExisting k (Center (Vec a))
  exact PointedFusionCategory.ofExisting k (Center (Vec a)) (centralPair_pointed a)

def gradingMarking : Marking (form a).val (fun x => (show Vec a from L x)) where
  a := a
  diag _ := rfl
  E := LinearBraidedEquivalence.refl
  lines _ := ⟨Iso.refl _⟩

/-- Proposition 5.8 with a prescribed representative for each central line.
Both the associator and the braided equivalence are part of the marking. -/
def doubleMarking : Marking (G := G × (G →* kˣ)) (k := k) (C := Center (Vec a))
    (PointedPicard.double.{u,u} (form a)) (fun z => (centralPair a z).obj) := by
  apply Classical.choice
  obtain ⟨H,grp,fin,b,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence k (Z)
  obtain ⟨f,t⟩ := central_labels b (h := assoc a) E.equiv.functor
  have inj : Function.Injective f := by
    intro x y h
    have i := t x
    rw [h] at i
    exact (simpleClassEquiv k (G := H)).injective (SimpleClass.of_eq_iff.mpr
      ⟨E.equiv.functor.preimageIso (i.some ≪≫ (t y).some.symm)⟩)
  have sur : Function.Surjective f := by
    intro P
    let : Simple (𝟙_ (Z)) := FusionCategory.simpleUnit k
    let : Simple P.obj := P.invertible.simple
    have s := simple_obj E.equiv.inverse P.obj
    obtain ⟨x,⟨i⟩⟩ := @GradedVec.line_iso_simple k _ H (E.equiv.inverse.obj P.obj) s
    exact ⟨x,(f x).eq_of_iso ((t x).some.symm ≪≫ E.equiv.functor.mapIso i ≪≫
      E.equiv.counitIso.app _)⟩
  let u := MulEquiv.ofBijective f ⟨inj,sur⟩
  let j : G × (G →* kˣ) ≃* H := (centralPairEquiv a).trans u.symm
  have e (z : G × (G →* kˣ)) : f (j z) = centralPair a z := u.apply_symm_apply _
  have lines (z : G × (G →* kˣ)) :
      Nonempty (E.equiv.functor.obj (L (j z)) ≅ (centralPair a z).obj) := by
    have h := t (j z)
    rw [e] at h
    exact h
  let w : cocycles (G × (G →* kˣ)) kˣ := pull j.toMonoidHom b
  have d (z : G × (G →* kˣ)) : w.val.2 z z = PointedPicard.double.{u,u} (form a) z :=
    (label_scalar b (h := assoc a) E.equiv.functor (j z) (centralPair a z) (lines z).some).symm
  let T := equivalenceOfIsometry w b j (fun _ => rfl)
  exact ⟨⟨w,d,T.trans E,fun z =>
    ⟨E.equiv.functor.mapIso (equivalenceOfIsometry_line w b j (fun _ => rfl) z).some ≪≫
      (lines z).some⟩⟩⟩

def orthogonalEquiv : BraidedAutEquivClass k (Vec a) ≃* PointedPicard.orthogonal (form a).val :=
  (gradingMarking a).autEquiv

def doubleOrthogonalEquiv :
    BraidedAutEquivClass k (Z) ≃* PointedPicard.orthogonal (PointedPicard.double (form a)) :=
  (doubleMarking a).autEquiv

end CatLib.AbelianThreeCocycle
