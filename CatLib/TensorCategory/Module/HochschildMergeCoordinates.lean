/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:23:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildMultiplicationFaces
public import CatLib.TensorCategory.Module.HochschildTransposeTransport

/-! # Adjacent faces in the common tensor-functor coordinates -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal MonObj Words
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

/-- The generalized element of the algebra obtained by evaluating a bar cochain
on the coefficient word and using the exterior tensorator. -/
def wordElement (n : ℕ) (w : Word Cᴹᵒᵖ n) (f : power (endAlgebra h) n ⟶ A) :
    (J).obj (wordPair n w) ⟶ A := (exteriorWordIso k T n w).inv ≫ coefficientWord (H) n w ≫ f

theorem coordinate_wordElement (n : ℕ) (w : Word Cᴹᵒᵖ n) (f : power (endAlgebra h) n ⟶ A) :
    letI := wordPairing n w
    coordinate r h (wordElement k h T r n w f) = wordComponents k h T r.orbit n f w := by
  rw [wordComponents_apply,componentEquiv_pureForm]
  rfl

omit [RigidCategory E] in
theorem wordElement_merge (n : ℕ) (i : Fin (n+1)) (w : Word Cᴹᵒᵖ (n+2))
    (f : power (endAlgebra h) (n+1) ⟶ A) :
    wordElement k h T r (n+2) w (mergeFace (endAlgebra h) n i ≫ f) =
      (J).map (mergePair n i w).hom ≫ wordElement k h T r (n+1) (merge n i w) f := by
  apply (cancel_epi (exteriorWordIso k T (n+2) w).hom).mp
  unfold wordElement
  let e := exteriorWordIso k T (n+1) (merge n i w)
  let a := coefficientWord (H) (n+1) (merge n i w)
  have outer := exteriorWordIso_merge k T n i w =≫ (e.inv ≫ a ≫ f)
  refine ((exteriorWordIso k T (n+2) w).hom_inv_id_assoc _).trans ?_
  have inner := coefficientWord_mergeFace k h T r n i w =≫ f
  refine (Category.assoc _ _ _).symm.trans (inner.trans ?_)
  simpa only [e,Category.assoc,Iso.hom_inv_id_assoc] using outer.symm

/-- An internal coface on the n-ary tensor endomorphisms merges the indicated
adjacent variables, with conjugation by the canonical rebracketing. -/
theorem wordComponents_mergeFace (n : ℕ) (i : Fin (n+1)) (w : Word Cᴹᵒᵖ (n+2))
    (f : power (endAlgebra h) (n+1) ⟶ A) :
    wordComponents k h T r.orbit (n+2) (mergeFace (endAlgebra h) n i ≫ f) w =
      (mergePair n i w).hom.1 ≫ wordComponents k h T r.orbit (n+1) f (merge n i w) ≫
      (mergePair n i w).inv.1 := by
  let := wordPairing (n+2) w
  let := wordPairing (n+1) (merge n i w)
  let b := wordElement k h T r (n+1) (merge n i w) (multiplyWord (endAlgebra h) (n+1))
  have eq : coordinate r h b = 𝟙 _ := (coordinate_wordElement k h T r _ _ _).trans (wordComponents_multiplyWord k h T r _ _)
  have eq' : coordinate r h ((J).map (mergePair n i w).hom ≫ b) = 𝟙 _ := by
    change coordinate r h ((J).map (mergePair n i w).hom ≫ wordElement k h T r _ _ _) = 𝟙 _
    rw [← wordElement_merge,coordinate_wordElement, mergeFace_multiplyWord,wordComponents_multiplyWord]
  have e := coordinate_relabel r h (mergePair n i w) b eq eq' (wordElement k h T r (n+1) (merge n i w) f)
  rw [← wordElement_merge,coordinate_wordElement,coordinate_wordElement] at e
  exact e

end CatLib.InternalHochschild
