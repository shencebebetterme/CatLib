/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:54:44 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildCochains
public import CatLib.TensorCategory.Module.HochschildTensorFunctor

/-! # Comparison with endomorphisms of the ordinary tensor functor (EGNO 7.22.7)

The coefficient proof labels variables by their duals. Reindexing the tuple
category along this equivalence removes the duals in every degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Opposite
open scoped CategoryTheory.Prod MonoidalLeftAction
open Words
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Words.tupleCategory FiniteMultitensorCategory.reverseTensor
universe v l
local notation "Word" => DavydovYetter.Multilinear.Word

section
variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The tensor functor pulled back along the equivalence on all input variables. -/
abbrev labelledTensor (C : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C] (n : ℕ) :
    (Word Cᴹᵒᵖ n)ᵒᵖ ⥤ C :=
  (relabel (dualKernel (unmopEquiv C)) n).functor ⋙ tensorFunctor C n

/-- Identify the value of the pullback with the explicitly right-associated tensor word. -/
def labelledIso : (n : ℕ) → (w : Word Cᴹᵒᵖ n) →
    (labelledTensor C n).obj (op w) ≅ (wordPair n w).1
  | 0, _ => Iso.refl _
  | n+1, w => whiskerLeftIso ((unmop w.1)ᘁ : C) (labelledIso n w.2)

theorem labelled_step {n : ℕ} {x y : Word Cᴹᵒᵖ n} (q : Step Cᴹᵒᵖ x y) :
    (labelledTensor C n).map q.toHom.op ≫ (labelledIso n x).hom =
      (labelledIso n y).hom ≫ q.positive := by
  induction q with
  | @head n X Y g s =>
    change (rightAdjointMate g.unmop ⊗ₘ (labelledTensor C n).map (𝟙 s).op) ≫ _ ◁ _ = _ ◁ _ ≫ rightAdjointMate g.unmop ▷ _
    rw [op_id,(labelledTensor C n).map_id,tensorHom_id,whisker_exchange]
  | @tail n x y Z q ih =>
    change (rightAdjointMate (𝟙 (unmop Z)) ⊗ₘ (labelledTensor C n).map q.toHom.op) ≫ _ ◁ _ = _ ◁ _ ≫ _ ◁ q.positive
    rw [rightAdjointMate_id,id_tensorHom,← whiskerLeft_comp,← whiskerLeft_comp,ih]

end
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C]
local notation "P" => (unmopEquiv C)

/-- A family natural on elementary tensor arrows gives a natural transformation on the whole product. -/
def wordEndEquiv (n : ℕ) : tensorCochains (C := C) k n ≃ₗ[k] (labelledTensor C n ⟶ labelledTensor C n) where
  toFun b := {
    app x := (labelledIso n x.unop).hom ≫ b.val x.unop ≫ (labelledIso n x.unop).inv
    naturality := fun _ _ g => natural_of_steps n _ _
      (fun x => (labelledIso n x.unop).hom ≫ b.val x.unop ≫ (labelledIso n x.unop).inv) (by
        intro x y q
        apply (cancel_mono (labelledIso n x).hom).mp
        simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
        rw [← Category.assoc, labelled_step,Category.assoc,← b.property q]
        simp) g }
  invFun a := ⟨fun x => (labelledIso n x).inv ≫ a.app (op x) ≫ (labelledIso n x).hom, by
    intro x y q
    apply (cancel_epi (labelledIso n y).hom).mp
    simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]
    rw [← labelled_step q]
    simp [Category.assoc]
    change a.app (op y) ≫ (labelledIso n y).hom ≫ q.positive =
      (labelledTensor C n).map q.toHom.op ≫ a.app (op x) ≫ (labelledIso n x).hom
    rw [← labelled_step q,a.naturality_assoc]⟩
  left_inv b := by ext x; change _ ≫ (_ ≫ _ ≫ _) ≫ _ = _; simp
  right_inv a := by ext x; change _ ≫ (_ ≫ _ ≫ _) ≫ _ = _; simp
  map_add' := fun a b => by ext; simp [Preadditive.comp_add,Preadditive.add_comp]
  map_smul' := fun r b => by ext; simp [Linear.comp_smul,Linear.smul_comp]

/-- Whiskering with an equivalence gives a linear isomorphism on natural endomorphisms. -/
def reindexTensor (n : ℕ) : (tensorFunctor C n ⟶ tensorFunctor C n) ≃ₗ[k]
    (labelledTensor C n ⟶ labelledTensor C n) :=
  let e := relabel (dualKernel (unmopEquiv C)) n
  LinearEquiv.ofBijective
    { toFun := fun a => Functor.whiskerLeft e.functor a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ((e.congrLeft (E := C)).fullyFaithfulInverse.map_bijective _ _)

variable [Abelian E] [Linear k E] [MonoidalCategory E] [RigidCategory E] [MonoidalLeftAction E C]
  [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (o : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ (𝟭 C).prod (unmopEquiv C).functor ⋙ tensor C)

/-- The two cochain spaces in (7.82), with the original variables of C. -/
def tensorFunctorEquiv (n : ℕ) : (power (ModuleInternalHom.endAlgebra h) n ⟶ A) ≃ₗ[k]
    (tensorFunctor C n ⟶ tensorFunctor C n) :=
  degreeEquiv k h T o n ≪≫ₗ wordEndEquiv k n ≪≫ₗ (reindexTensor k n).symm

end CatLib.InternalHochschild
