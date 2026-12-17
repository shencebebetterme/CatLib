/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:25:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildMergeCoordinates

/-! # The final action face in the common tensor-functor coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal MonObj Words
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor
universe v l
section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
local notation "Word" => DavydovYetter.Multilinear.Word
@[instance_reducible] def lastPairing (n : ℕ) (w : Word Cᴹᵒᵖ n) (x : Cᴹᵒᵖ) :
    ExactPairing (wordPair n w ⊗ coefficientPair x).2.unmop (wordPair n w ⊗ coefficientPair x).1 :=
  @ExactPairing.tensor C _ _ (unmop x) (wordPair n w).2.unmop _ _ inferInstance (wordPairing n w)

end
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

/-- The generalized element for the word parenthesized at its last slot. -/
def lastElement (n : ℕ) (w : Word Cᴹᵒᵖ n) (x : Cᴹᵒᵖ) (f : power (endAlgebra h) (n+1) ⟶ A) :
    (J).obj (wordPair n w ⊗ coefficientPair x) ⟶ A :=
    (μIso (J) (wordPair n w) (coefficientPair x)).inv ≫
    (exteriorWordIso k T n w).inv ▷ (J).obj (coefficientPair x) ≫ (splitWord T V n w x).inv ≫
      coefficientWord (H) (n+1) (snoc n w x) ≫ f

omit [RigidCategory E] in
theorem coordinate_lastElement (n : ℕ) (w : Word Cᴹᵒᵖ n) (x : Cᴹᵒᵖ) (f : power (endAlgebra h) (n+1) ⟶ A) :
    letI := lastPairing n w x
    coordinate r h (lastElement k h T r n w x f) = lastComponent k h T r n w x f := rfl

omit [RigidCategory E] in
theorem wordElement_snoc (n : ℕ) (w : Word Cᴹᵒᵖ n) (x : Cᴹᵒᵖ)
    (f : power (endAlgebra h) (n+1) ⟶ A) :
    wordElement k h T r (n+1) (snoc n w x) f = (J).map (splitPair n w x).hom ≫ lastElement k h T r n w x f := by
  apply (cancel_epi (exteriorWordIso k T (n+1) (snoc n w x)).hom).mp
  let e := exteriorWordIso k T n w
  let q := splitWord T V n w x
  let m := μIso (J) (wordPair n w) (coefficientPair x)
  let a := coefficientWord (H) (n+1) (snoc n w x) ≫ f
  unfold wordElement lastElement
  refine ((exteriorWordIso k T (n+1) (snoc n w x)).hom_inv_id_assoc _).trans ?_
  have eq := exteriorWordIso_split k T n w x =≫ (m.inv ≫ e.inv ▷ (J).obj (coefficientPair x) ≫ q.inv ≫ a)
  change (_ ≫ _) ≫ _ = (q.hom ≫ e.hom ▷ _ ≫ m.hom) ≫ m.inv ≫ e.inv ▷ _ ≫ q.inv ≫ a at eq
  let j := whiskerRightIso e ((J).obj (coefficientPair x))
  change (_ ≫ _) ≫ _ = (q.hom ≫ j.hom ≫ m.hom) ≫ m.inv ≫ j.inv ≫ q.inv ≫ a at eq
  simpa only [Category.assoc,Iso.hom_inv_id_assoc] using eq.symm

/-- In the common coordinates the final coface tensors with the identity after
the canonical rebracketing that exposes the final variable. -/
theorem wordComponents_rightFace (n : ℕ) (w : Word Cᴹᵒᵖ n) (x : Cᴹᵒᵖ) (f : power (endAlgebra h) n ⟶ A) :
    wordComponents k h T r.orbit (n+1) ((splitLast (endAlgebra h) n).hom ≫ f ▷ A ≫ μ[(endAlgebra h).X]) (snoc n w x) =
      (splitPair n w x).hom.1 ≫ wordComponents k h T r.orbit n f w ▷ ((unmop x)ᘁ : C) ≫ (splitPair n w x).inv.1 := by
  let := wordPairing (n+1) (snoc n w x)
  let := lastPairing n w x
  let a := endAlgebra h
  let b := lastElement k h T r n w x (multiplyWord a (n+1))
  have eq : coordinate r h b = 𝟙 _ := by
    change coordinate r h (lastElement k h T r n w x (multiplyWord a (n+1))) = 𝟙 _
    rw [coordinate_lastElement,← splitLast_multiplyWord a n]
    refine (lastComponent_rightFace k h T r n w x (multiplyWord a n)).trans ?_
    rw [wordComponents_multiplyWord,id_whiskerRight]
    rfl
  have eq' : coordinate r h ((J).map (splitPair n w x).hom ≫ b) = 𝟙 _ := by
    change coordinate r h ((J).map (splitPair n w x).hom ≫ lastElement k h T r _ _ _ _) = 𝟙 _
    rw [← wordElement_snoc,coordinate_wordElement,wordComponents_multiplyWord]
  have e := coordinate_relabel r h (splitPair n w x) b eq eq'
    (lastElement k h T r n w x ((splitLast a n).hom ≫ f ▷ A ≫ μ[a.X]))
  rw [← wordElement_snoc,coordinate_wordElement,coordinate_lastElement,lastComponent_rightFace] at e
  exact e

end CatLib.InternalHochschild
