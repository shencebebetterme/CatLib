module

public import CatLib.CategoryTheory.Monoidal.WordCoherence
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import CatLib.TensorCategory.Pivotal.Trace

/-!
# Signed boundary words of oriented diagrams

An upward strand labeled `a` denotes `F a`. A downward strand denotes
`(F a)ᘁ`. Turning a boundary around reverses both the order and the signs.
We use Mathlib's parenthesized words, so the comparison for a tensor word
is the actual order-reversing right-duality isomorphism.

See Bakalov and Kirillov, *Lectures on Tensor Categories and Modular
Functors*, §§2.1–2.3, and EGNO, *Tensor Categories*, §§2.10 and 4.7.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

namespace PivotalStructure

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) {X Y U V : C}

/-- Turn a duality comparison `e : Y ≅ Xᘁ` around using `X ≅ Xᘁᘁ`. -/
def turn (e : Y ≅ Xᘁ) : X ≅ Yᘁ := p.iso.app X ≪≫ dualIso e

/-- Two turns cancel by naturality of the pivot and `j_(Xᘁ) = (j_X⁻¹)ᘁ`. -/
@[simp] theorem turn_turn (e : Y ≅ Xᘁ) : p.turn (p.turn e) = e := by
  apply Iso.ext
  change p.iso.hom.app Y ≫ (p.iso.hom.app X ≫ e.homᘁ)ᘁ = e.hom
  rw [comp_rightAdjointMate, ← Category.assoc]
  have h : p.iso.hom.app Y ≫ e.homᘁᘁ = e.hom ≫ p.iso.hom.app (Xᘁ : C) :=
    (p.iso.hom.naturality e.hom).symm
  rw [h, pivotal_dual_component p (Iso.ext (pivotal_unit_component p)), Category.assoc,
    ← comp_rightAdjointMate, p.iso.hom_inv_id_app, rightAdjointMate_id]
  exact Category.comp_id e.hom

/-- For `Y ≅ Xᘁ` and `V ≅ Uᘁ`, turn the pairing between `X ⊗ U` and `V ⊗ Y`
one factor at a time. The inner and outer reversals have opposite orders. -/
theorem turn_tensor (e : Y ≅ Xᘁ) (f : V ≅ Uᘁ) :
    p.turn ((f ⊗ᵢ e) ≪≫ (rightDualTensorIso X U).symm) =
      (p.turn e ⊗ᵢ p.turn f) ≪≫ (rightDualTensorIso V Y).symm := by
  apply Iso.ext
  apply (cancel_mono (rightDualTensorIso V Y).hom).mp
  change (p.iso.hom.app (X ⊗ U) ≫
      ((f.hom ⊗ₘ e.hom) ≫ (rightDualTensorIso X U).inv)ᘁ) ≫ _ =
    (((p.iso.hom.app X ≫ e.homᘁ) ⊗ₘ (p.iso.hom.app U ≫ f.homᘁ)) ≫
      (rightDualTensorIso V Y).inv) ≫ _
  rw [p.tensor, comp_rightAdjointMate]
  simp only [doubleDualTensor, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    FusionCenter.rightDualTensor_natural, Iso.inv_hom_id, Category.comp_id]
  change _ ≫ _ ≫ (dualIso (rightDualTensorIso X U)).hom ≫
    (dualIso (rightDualTensorIso X U)).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom]

end PivotalStructure

namespace TQFT
universe u v w
variable {ι : Type u}

/-- One signed label, with `up a` and `down a` denoting opposite orientations. -/
inductive Strand (ι : Type u) where
  | up (a : ι)
  | down (a : ι)
  deriving DecidableEq

/-- Reverse the orientation while keeping the underlying color. -/
def Strand.flip : Strand ι → Strand ι
  | .up a => .down a
  | .down a => .up a

@[simp] theorem Strand.flip_flip (a : Strand ι) : a.flip.flip = a := by cases a <;> rfl

/-- Parenthesized boundary words. The empty word is `𝟙_ (Word ι)` and
concatenation is `X ⊗ Y`. Use `TensorWord.bracket` for an ordered list. -/
abbrev Word (ι : Type u) := FreeMonoidalCategory (Strand ι)

namespace Word

/-- Reverse a boundary, so `(X ⊗ Y)⁺ = Y⁺ ⊗ X⁺` and each orientation flips. -/
def reverse : Word ι → Word ι
  | .unit => .unit
  | .of a => .of a.flip
  | .tensor X Y => .tensor (reverse Y) (reverse X)

@[simp] theorem reverse_tensor (X Y : Word ι) :
    reverse (X ⊗ Y) = reverse Y ⊗ reverse X := rfl

@[simp] theorem reverse_reverse (X : Word ι) : reverse (reverse X) = X := by
  induction X <;> simp_all only [reverse, Strand.flip_flip]

/-- On underlying lists the operation is `List.reverse` followed by `Strand.flip`. -/
theorem leaves_reverse (X : Word ι) :
    TensorWord.leaves (reverse X) = (TensorWord.leaves X).reverse.map Strand.flip := by
  induction X <;> simp_all [reverse, TensorWord.leaves]

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (F : ι → C)

/-- A negative occurrence of `a` represents the chosen right dual `(F a)ᘁ`. -/
def label : Strand ι → C
  | .up a => F a
  | .down a => (F a)ᘁ

/-- Interpret the word with its given bracketing, `⟦X ⊗ Y⟧ = ⟦X⟧ ⊗ ⟦Y⟧`. -/
abbrev eval : Word ι → C := FreeMonoidalCategory.projectObj (label F)

/-- Structural maps act by the strong monoidal functor `Word ι ⥤ C`. -/
abbrev evaluation : Word ι ⥤ C := FreeMonoidalCategory.project (label F)

@[simp] theorem eval_tensor (X Y : Word ι) :
    eval F (X ⊗ Y) = eval F X ⊗ eval F Y := rfl

@[simp] theorem eval_unit : eval F (𝟙_ (Word ι)) = 𝟙_ C := rfl

variable (p : PivotalStructure C)

/-- The comparison `⟦reverse X⟧ ≅ ⟦X⟧ᘁ`. Turning a downward strand back
up uses the pivot, and reversal of a tensor uses `rightDualTensorIso`. -/
def reversal : (X : Word ι) → eval F (reverse X) ≅ (eval F X)ᘁ
  | .unit => FusionCenter.unitRightDual.symm
  | .of (.up _) => Iso.refl _
  | .of (.down a) => p.iso.app (F a)
  | .tensor X Y => (reversal Y ⊗ᵢ reversal X) ≪≫
      (rightDualTensorIso (eval F X) (eval F Y)).symm

/-- Twice reversing the boundary agrees with the pivotal identification.
The source transport is along `reverse (reverse X) = X`. -/
theorem reversal_reverse (X : Word ι) :
    reversal F p (reverse X) =
      eqToIso (congrArg (eval F) (reverse_reverse X)) ≪≫ p.turn (reversal F p X) := by
  induction X with
  | unit =>
    apply Iso.ext
    change (FusionCenter.unitRightDual (C := C)).inv = 𝟙 _ ≫ p.iso.hom.app (𝟙_ C) ≫
      (FusionCenter.unitRightDual (C := C)).invᘁ
    rw [Category.id_comp, pivotal_unit_component]
    change _ = ((FusionCenter.unitRightDual (C := C)).inv ≫ (dualIso FusionCenter.unitRightDual).hom) ≫ (dualIso FusionCenter.unitRightDual).inv
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  | of a =>
    cases a with
    | up a =>
      apply Iso.ext
      change p.iso.hom.app (F a) = 𝟙 _ ≫ p.iso.hom.app (F a) ≫ (𝟙 ((F a)ᘁ : C))ᘁ
      rw [rightAdjointMate_id, Category.id_comp]
      exact (Category.comp_id (p.iso.hom.app (F a))).symm
    | down a =>
      apply Iso.ext
      change 𝟙 ((F a)ᘁ : C) = 𝟙 _ ≫ p.iso.hom.app ((F a)ᘁ : C) ≫ (p.iso.hom.app (F a))ᘁ
      rw [pivotal_dual_component p (Iso.ext (pivotal_unit_component p)), ← comp_rightAdjointMate,
        p.iso.hom_inv_id_app, rightAdjointMate_id, Category.id_comp]
      rfl
  | tensor X Y hx hy =>
    have transport {U V : Word ι} (h : U = X) (g : V = Y) :
        eqToIso (congrArg (eval F) (congrArg₂ FreeMonoidalCategory.tensor h g)) =
          (eqToIso (congrArg (eval F) h) ⊗ᵢ eqToIso (congrArg (eval F) g)) := by
      cases h
      cases g
      exact Iso.ext (id_tensorHom_id _ _).symm
    change (reversal F p (reverse X) ⊗ᵢ reversal F p (reverse Y)) ≪≫ _ = _ ≪≫
      p.turn ((reversal F p Y ⊗ᵢ reversal F p X) ≪≫
        (rightDualTensorIso (eval F X) (eval F Y)).symm)
    rw [hx, hy, p.turn_tensor]
    rw [transport (reverse_reverse X) (reverse_reverse Y)]
    apply Iso.ext
    simp only [Iso.trans_hom, tensorIso_hom]
    rw [← tensorHom_comp_tensorHom, Category.assoc]

end Word
end TQFT
end CatLib
