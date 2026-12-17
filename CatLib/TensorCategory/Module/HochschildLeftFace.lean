/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:09:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildCochains
public import CatLib.TensorCategory.Module.HochschildCoefficientProduct

/-! # The left Hochschild coface inserts an identity tensor factor -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal MonObj
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v l
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E] [RigidCategory E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
local notation "H" => algebraKernel k h T (unmopEquiv C) r.orbit
local notation "J" => T.tensor.obj
local notation "Word" => DavydovYetter.Multilinear.Word

omit [RigidCategory E] in
theorem componentEquiv_pureForm (n : ℕ) (w : Word Cᴹᵒᵖ n) (f : Words.diagonalProduct T V n w ⟶ A) :
    let := wordPairing n w
    componentEquiv k h T r.orbit n w f =
      transposeForm (wordPair n w).1 (pureForm r h (wordPair n w) ((exteriorWordIso k T n w).inv ≫ f)) := by
  let := wordPairing n w
  have he {X : E} (a : X ⟶ A) : actingHomLinearEquiv k h X a = h.homEquiv a := (h.homEquiv_eq _).symm
  simp only [componentEquiv, uncurry, LinearEquiv.trans_apply, Linear.homCongr_apply, Iso.refl_hom,
    Iso.refl_inv, Category.comp_id, Category.id_comp, he]
  rfl

/-- Evaluating the left action face at any tuple produces the identity of the first
factor tensored with the value on the remaining factors. -/
theorem wordComponents_leftFace (n : ℕ) (w : Word Cᴹᵒᵖ n) (X : Cᴹᵒᵖ) (f : power (endAlgebra h) n ⟶ A) :
    wordComponents k h T r.orbit (n+1) (A ◁ f ≫ μ[(endAlgebra h).X]) (X,w) =
      ((unmop X)ᘁ : C) ◁ wordComponents k h T r.orbit n f w := by
  let := wordPairing n w
  rw [wordComponents_apply,wordComponents_apply,componentEquiv_pureForm,componentEquiv_pureForm]
  let e := exteriorWordIso k T n w
  let d := Words.coefficientWord (H) n w
  let c := (H).coefficient X
  have prod : (exteriorWordIso k T (n+1) (X,w)).inv ≫
      Words.coefficientWord (H) (n+1) (X,w) ≫ A ◁ f ≫ μ[(endAlgebra h).X] =
      (μIso (J) (coefficientPair X) (wordPair n w)).inv ≫ (c ⊗ₘ (e.inv ≫ d ≫ f)) ≫ μ[(endAlgebra h).X] := by
    change (_ ≫ _ ◁ e.inv) ≫ (c ⊗ₘ d) ≫ A ◁ f ≫ _ = _
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc,← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ← Category.assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, Category.assoc]
  rw [prod]
  let v : (J).obj (wordPair n w) ⟶ A := e.inv ≫ d ≫ f
  let Y := ((unmop X)ᘁ : C)
  let W := (wordPair n w).1
  have m := pureForm_mul (P := coefficientPair X) (Q := wordPair n w) r h ((H).coefficient X) v
  rw [pureForm_coefficient] at m
  let pair : ExactPairing (coefficientPair X ⊗ wordPair n w).2.unmop (Y ⊗ W) :=
    @ExactPairing.tensor C _ _ (wordPair n w).2.unmop (unmop X) W Y (wordPairing n w) inferInstance
  refine (congrArg (@transposeForm C _ _ ((coefficientPair X ⊗ wordPair n w).1) _ _ pair) m).trans ?_
  change transposeForm (Y ⊗ W) (nestForm (P := coefficientPair X) (Q := wordPair n w) _ _) = _
  refine (transposeForm_nestForm (X' := Y) (Y' := W) (ε_ (unmop X) Y) (pureForm r h (wordPair n w) v)).trans ?_
  have idX : transposeForm ((unmop X)ᘁ : C) (ε_ (unmop X) ((unmop X)ᘁ)) = 𝟙 _ := by
    simpa using transposeForm_contract (X := unmop X) (𝟙 ((unmop X)ᘁ : C))
  rw [idX,id_tensorHom]

end CatLib.InternalHochschild
