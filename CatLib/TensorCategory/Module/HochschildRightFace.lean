/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:11:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildLeftFace
public import CatLib.TensorCategory.Module.HochschildAppend

/-! # The right Hochschild coface in coordinates split at the final slot -/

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

/-- Coordinates of an endomorphism evaluated at the appended word. The tensor word
is parenthesized at its final factor, as in the last coface of equation (7.79). -/
def lastComponent (n : ℕ) (w : Word Cᴹᵒᵖ n) (X : Cᴹᵒᵖ)
    (f : power (endAlgebra h) (n+1) ⟶ A) :
    (wordPair n w).1 ⊗ ((unmop X)ᘁ : C) ⟶ (wordPair n w).1 ⊗ ((unmop X)ᘁ : C) := by
  letI := wordPairing n w
  letI : ExactPairing ((wordPair n w) ⊗ coefficientPair X).2.unmop ((wordPair n w).1 ⊗ ((unmop X)ᘁ : C)) :=
    @ExactPairing.tensor C _ _ (unmop X) (wordPair n w).2.unmop _ _ inferInstance (wordPairing n w)
  exact transposeForm _ (pureForm r h ((wordPair n w) ⊗ coefficientPair X)
    ((μIso (J) (wordPair n w) (coefficientPair X)).inv ≫
    (exteriorWordIso k T n w).inv ▷ (J).obj (coefficientPair X) ≫
    (Words.splitWord T V n w X).inv ≫
    Words.coefficientWord (H) (n+1) (Words.snoc n w X) ≫ f))

/-- The right action face sends an evaluated cochain to its tensor product
with the identity on the final dual label. -/
theorem lastComponent_rightFace (n : ℕ) (w : Word Cᴹᵒᵖ n) (X : Cᴹᵒᵖ) (f : power (endAlgebra h) n ⟶ A) :
    lastComponent k h T r n w X ((splitLast (endAlgebra h) n).hom ≫ f ▷ A ≫ μ[(endAlgebra h).X]) =
      wordComponents k h T r.orbit n f w ▷ ((unmop X)ᘁ : C) := by
  let := wordPairing n w
  rw [wordComponents_apply, componentEquiv_pureForm]
  unfold lastComponent
  let d := Words.coefficientWord (H) n w
  let e := exteriorWordIso k T n w
  let c := (H).coefficient X
  have prod : e.inv ▷ (J).obj (coefficientPair X) ≫ (Words.splitWord T V n w X).inv ≫
      Words.coefficientWord (H) (n+1) (Words.snoc n w X) ≫ (splitLast (endAlgebra h) n).hom ≫
      f ▷ A ≫ μ[(endAlgebra h).X] = ((e.inv ≫ d ≫ f) ⊗ₘ c) ≫ μ[(endAlgebra h).X] := by
    rw [← Category.assoc (Words.coefficientWord ..),Words.coefficientWord_snoc (A := endAlgebra h) (H) n w X,Category.assoc,Iso.inv_hom_id_assoc]
    rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, ← Category.assoc,
      ← tensorHom_id, tensorHom_comp_tensorHom]
    change ((((e.inv ≫ d) ≫ f) ⊗ₘ (c ≫ 𝟙 A)) ≫ _) = _
    rw [Category.comp_id,Category.assoc]
  rw [prod]
  let u : (J).obj (wordPair n w) ⟶ A := e.inv ≫ d ≫ f
  let Y := ((unmop X)ᘁ : C)
  let W := (wordPair n w).1
  have m := pureForm_mul (P := wordPair n w) (Q := coefficientPair X) r h u ((H).coefficient X)
  rw [pureForm_coefficient] at m
  let pair : ExactPairing ((wordPair n w) ⊗ coefficientPair X).2.unmop (W ⊗ Y) :=
    @ExactPairing.tensor C _ _ (unmop X) (wordPair n w).2.unmop Y W inferInstance (wordPairing n w)
  refine (congrArg (@transposeForm C _ _ ((wordPair n w ⊗ coefficientPair X).1) _ _ pair) m).trans ?_
  refine (transposeForm_nestForm (X' := W) (Y' := Y) (pureForm r h (wordPair n w) u) (ε_ (unmop X) Y)).trans ?_
  have idX : transposeForm ((unmop X)ᘁ : C) (ε_ (unmop X) ((unmop X)ᘁ)) = 𝟙 _ := by
    simpa using transposeForm_contract (X := unmop X) (𝟙 ((unmop X)ᘁ : C))
  rw [idX,tensorHom_id]

end CatLib.InternalHochschild
