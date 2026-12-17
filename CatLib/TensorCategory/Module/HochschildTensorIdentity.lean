/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:14:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildLeftFace
public import CatLib.TensorCategory.Module.HochschildDegree

/-! # The canonical multiplication corresponds to the identity of tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Functor.Monoidal MonObj
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] FiniteMultitensorCategory.reverseTensor Words.tupleCategory
universe v l
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E] [RigidCategory E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
local notation "J" => T.tensor.obj
local notation "Word" => DavydovYetter.Multilinear.Word

omit [RigidCategory E] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k] in
theorem pureForm_algebraUnit :
    pureForm r h (𝟙_ _) ((εIso (J)).inv ≫ η[(endAlgebra h).X]) = (ρ_ (𝟙_ C)).hom := by
  have ev : h.homEquiv η[(endAlgebra h).X] = (λₗ[E] (𝟙_ C)).hom := h.homEquiv.apply_symm_apply _
  apply (cancel_epi (r.orbit.hom.app (𝟙_ _))).mp
  unfold pureForm
  refine ((r.orbit.app (𝟙_ _)).hom_inv_id_assoc _).trans ?_
  rw [h.homEquiv_comp]
  change (εIso (J)).inv ⊵ₗ (𝟙_ C) ≫ h.homEquiv _ = ((r.iso (𝟙_ _) _).hom ≫ (ρ_ (𝟙_ C)).hom ▷ (𝟙_ C)) ≫ _
  rw [ev]
  apply (cancel_epi ((εIso (J)).hom ⊵ₗ (𝟙_ C))).mp
  rw [← comp_actionHomLeft_assoc,Iso.hom_inv_id,id_actionHomLeft,Category.id_comp,Category.assoc,
    ← Category.assoc _ (r.iso _ _).hom, r.unit, Category.assoc]
  monoidal

theorem wordComponents_algebraUnit (w : Word Cᴹᵒᵖ 0) :
    wordComponents k h T r.orbit 0 η[(endAlgebra h).X] w = 𝟙 _ := by
  rw [wordComponents_apply,componentEquiv_pureForm]
  change @transposeForm C _ _ (𝟙_ C) (𝟙_ C) (𝟙_ C) exactPairingUnit
    (pureForm r h (𝟙_ _) ((εIso (J)).inv ≫ 𝟙 _ ≫ η[(endAlgebra h).X])) = 𝟙 _
  rw [Category.id_comp,pureForm_algebraUnit]
  change @transposeForm C _ _ (𝟙_ C) (𝟙_ C) (𝟙_ C) exactPairingUnit (@ExactPairing.evaluation' C _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit) = 𝟙 _
  exact (by simpa only [id_whiskerRight,Category.id_comp,ExactPairing.evaluation] using (@transposeForm_contract C _ _ (𝟙_ C) (𝟙_ C) (𝟙_ C) exactPairingUnit (𝟙 _)))

/-- The iterated multiplication, including the trailing unit in our tensor powers. -/
def multiplyWord {B : Type*} [Category* B] [MonoidalCategory B] (A : Mon B) :
    (n : ℕ) → (power A n ⟶ A.X)
  | 0 => η[A.X]
  | n+1 => A.X ◁ multiplyWord A n ≫ μ[A.X]

theorem wordComponents_multiplyWord (n : ℕ) (w : Word Cᴹᵒᵖ n) :
    wordComponents k h T r.orbit n (multiplyWord (endAlgebra h) n) w = 𝟙 _ := by
  induction n with
  | zero => exact wordComponents_algebraUnit k h T r w
  | succ n ih =>
    obtain ⟨x,w⟩ := w
    refine (wordComponents_leftFace k h T r n w x (multiplyWord (endAlgebra h) n)).trans ?_
    rw [ih,whiskerLeft_id]
    rfl

/-- In all degrees the n-fold multiplication is the identity of the n-ary tensor
functor. In degree two this is the multiplication comparison used by EGNO. -/
theorem tensorFunctorEquiv_multiplyWord (n : ℕ) :
    tensorFunctorEquiv k h T r.orbit n (multiplyWord (endAlgebra h) n) = 𝟙 _ := by
  apply (reindexTensor k n).injective
  change reindexTensor k n ((reindexTensor k n).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  ext w
  change (labelledIso n w.unop).hom ≫ wordComponents k h T r.orbit n _ w.unop ≫ (labelledIso n w.unop).inv = 𝟙 _
  rw [wordComponents_multiplyWord,Category.id_comp,Iso.hom_inv_id]

end CatLib.InternalHochschild
