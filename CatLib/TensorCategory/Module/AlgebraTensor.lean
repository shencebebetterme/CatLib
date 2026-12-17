/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:11:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.InternalRightModules
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Étale algebras and balanced tensor products

The relative tensor product represents balanced arrows out of an ordinary
tensor product (EGNO, *Tensor Categories*, §7.8). The monoidal structure on
bimodules comes from the endomorphisms in Mathlib's bicategory of algebras.
The étale and connected conditions are those of Davydov, Müger, Nikshych and
Ostrik, *The Witt group of non-degenerate braided fusion categories*, Definition 3.1.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- An étale algebra in a braided category is a commutative separable algebra. -/
def IsEtaleAlgebraObject [BraidedCategory C] (A : C) [MonObj A] : Prop :=
  IsCommMonObj A ∧ IsSeparableAlgebraObject A

/-- An étale algebra `A` is connected when `dimₖ Hom_C(𝟙_C,A) = 1`. -/
def IsConnectedEtaleAlgebraObject (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [BraidedCategory C] (A : C) [MonObj A] : Prop :=
  IsEtaleAlgebraObject A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1

/-- The canonical multiplication and comultiplication on the unit give a Frobenius algebra. -/
theorem isFrobenius_tensorUnit :
    letI := ComonObj.instTensorUnit C
    IsFrobeniusAlgebraObject (𝟙_ C) := by
  constructor
  · change (λ_ _).hom ≫ (λ_ _).inv = (𝟙_ C) ◁ (λ_ _).inv ≫ _ ≫ (λ_ _).hom ▷ _
    monoidal
  · change (λ_ _).hom ≫ (λ_ _).inv = (λ_ _).inv ▷ (𝟙_ C) ≫ _ ≫ _ ◁ (λ_ _).hom
    monoidal

/-- A Frobenius algebra whose comultiplication splits multiplication is separable. -/
theorem isSeparable_of_frobenius {A : C} [MonObj A] [ComonObj A]
    (h : IsFrobeniusAlgebraObject A) (special : ComonObj.comul (X := A) ≫ μ[A] = 𝟙 A) :
    IsSeparableAlgebraObject A := ⟨_, h, special⟩

/-- The tensor unit is a separable algebra. Its multiplication is a unitor. -/
theorem isSeparable_tensorUnit : IsSeparableAlgebraObject (𝟙_ C) := by
  let := ComonObj.instTensorUnit C
  exact isSeparable_of_frobenius isFrobenius_tensorUnit (Iso.inv_hom_id _)

/-- In a braided linear category with scalar unit endomorphisms, the
canonical algebra on the unit is connected étale. -/
theorem isConnectedEtale_tensorUnit (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [BraidedCategory C] (scalars : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    IsConnectedEtaleAlgebraObject k (𝟙_ C) := by
  refine ⟨⟨inferInstance, isSeparable_tensorUnit⟩, ?_⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) scalars
  rw [← (End.linearEquiv (X := 𝟙_ C) (R := k)).finrank_eq, ← e.toLinearEquiv.finrank_eq,
    Module.finrank_self]

namespace relativeTensor

variable {A M N : C} [MonObj A] (r : RightModuleObject A M) [ModObj A N]

/-- Moving the middle algebra factor across the arrow gives the same map. -/
def Balanced {T : C} (f : M ⊗ N ⟶ T) : Prop :=
  r.act ▷ N ≫ f = ((α_ M A N).hom ≫ M ◁ γ[A,N]) ≫ f

variable [HasCoequalizers C]

/-- The canonical balanced quotient map. -/
def π : M ⊗ N ⟶ relativeTensor r (N := N) := coequalizer.π _ _

theorem balanced_π : Balanced r (π r (N := N)) := coequalizer.condition _ _

/-- Maps from the relative tensor product correspond to balanced maps. -/
def homEquiv (T : C) :
    (relativeTensor r (N := N) ⟶ T) ≃ { f : M ⊗ N ⟶ T // Balanced r f } where
  toFun g := ⟨π r ≫ g, by
    simpa only [Balanced, ← Category.assoc] using congrArg (· ≫ g) (balanced_π r (N := N))⟩
  invFun f := coequalizer.desc f.val f.property
  left_inv _ := coequalizer.hom_ext (coequalizer.π_desc ..)
  right_inv _ := Subtype.ext (coequalizer.π_desc ..)

/-- Naturality of the balanced universal property in the target. -/
theorem homEquiv_comp {T U : C} (g : relativeTensor r (N := N) ⟶ T) (f : T ⟶ U) :
    ((homEquiv r U) (g ≫ f)).val = ((homEquiv r T) g).val ≫ f :=
  (Category.assoc _ _ _).symm

end relativeTensor

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

attribute [local instance] Bimod.monBicategory

/-- Composition in the bicategory of internal algebras makes the category
of endobimodules monoidal. Its associators and unitors are those of Mathlib. -/
instance bimoduleMonoidalCategory (A : Mon C) : MonoidalCategory (Bimod A A) :=
  inferInstanceAs (MonoidalCategory (EndMonoidal A))

@[simp] theorem bimodule_tensor (A : Mon C) (P Q : Bimod A A) :
    P ⊗ Q = Bimod.tensorBimod P Q := rfl

@[simp] theorem bimodule_unit (A : Mon C) : 𝟙_ (Bimod A A) = Bimod.regular A := rfl

end CatLib
