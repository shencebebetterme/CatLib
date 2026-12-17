/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:37:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildTuples
public import CatLib.TensorCategory.Module.HochschildKernel
public import CatLib.TensorCategory.Module.PrecompositionExact

/-! # Endomorphisms obtained by evaluating Hochschild cochains on a tensor word -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite ModuleInternalHom Opposite
open Functor.Monoidal
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v l
local notation "Word" => DavydovYetter.Multilinear.Word

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Tensor the positive and negative variables separately. -/
def wordPair : (n : ℕ) → Word Cᴹᵒᵖ n → C × Cᴹᵒᵖ
  | 0, _ => (𝟙_ C,𝟙_ Cᴹᵒᵖ)
  | n+1, y => (((unmop y.1)ᘁ : C),y.1) ⊗ wordPair n y.2

/-- Duality reverses the negative tensor factors in the enveloping category. -/
@[instance_reducible] def wordPairing : (n : ℕ) → (y : Word Cᴹᵒᵖ n) →
    ExactPairing (unmop (wordPair n y).2) (wordPair n y).1
  | 0, _ => exactPairingUnit
  | n+1, y =>
    letI := wordPairing n y.2
    inferInstanceAs (ExactPairing ((unmop (wordPair n y.2).2) ⊗ (unmop y.1))
      (((unmop y.1)ᘁ : C) ⊗ (wordPair n y.2).1))

end

attribute [local instance] FiniteMultitensorCategory.reverseTensor
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [Abelian E] [Linear k E] [MonoidalCategory E] [RigidCategory E]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A)
  (T : DeligneTensorProduct.{v,max (v+1) l} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]

local notation "U" => (unmopEquiv C)
local notation "V" => Equivalence.functor (dualKernel (unmopEquiv C))
variable (o : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ (𝟭 C).prod (unmopEquiv C).functor ⋙ tensor C)

/-- The monoidal exterior functor combines a word into one exterior pair. -/
def exteriorWordIso : (n : ℕ) → (y : Word Cᴹᵒᵖ n) →
    Words.diagonalProduct T V n y ≅ T.tensor.obj.obj (wordPair n y)
  | 0, _ => εIso T.tensor.obj
  | n+1, y => whiskerLeftIso _ (exteriorWordIso n y.2) ≪≫ μIso T.tensor.obj _ _

/-- Evaluating a cochain on an exterior word and using rigidity gives an
endomorphism of the tensor product of its positive entries. -/
def componentEquiv (n : ℕ) (y : Word Cᴹᵒᵖ n) :
    (Words.diagonalProduct T V n y ⟶ A) ≃ₗ[k] ((wordPair n y).1 ⟶ (wordPair n y).1) := by
  letI := wordPairing n y
  exact Linear.homCongr k (exteriorWordIso k T n y) (Iso.refl A) ≪≫ₗ
    uncurry k h T U o _ _ ≪≫ₗ
    tensorRightHomLinearEquiv k (wordPair n y).1 (unmop (wordPair n y).2) (wordPair n y).1 (𝟙_ C) ≪≫ₗ
    Linear.homCongr k (Iso.refl _) (λ_ _)

/-- Cochains inject into endomorphisms of tensor products indexed by all tuples;
the image is exactly the dinaturality condition on the matrix coefficients. -/
def wordComponents (n : ℕ) : (power (endAlgebra h) n ⟶ A) ↪
    ((y : Word Cᴹᵒᵖ n) → (wordPair n y).1 ⟶ (wordPair n y).1) :=
  (Words.equivalence (algebraKernel k h T U o) n (𝟭 E)).toEmbedding.trans <|
    Function.Embedding.subtype _ |>.trans <| (Words.components A n (𝟭 E)).toEmbedding.trans <|
      (Equiv.piCongrRight (fun y => (componentEquiv k h T o n y).toEquiv)).toEmbedding

end CatLib.InternalHochschild
