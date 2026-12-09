module

public import CatLib.TensorCategory.Module.InternalRightModules
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Étale algebras and balanced tensor products

The relative tensor product represents balanced arrows out of an ordinary
tensor product (EGNO, *Tensor Categories*, §7.8). The monoidal structure on
bimodules comes from the endomorphisms in Mathlib's bicategory of algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Limits MonObj

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- An étale algebra in a braided category is a commutative separable algebra. -/
def IsEtaleAlgebraObject [BraidedCategory C] (A : C) [MonObj A] : Prop :=
  IsCommMonObj A ∧ IsSeparableAlgebraObject A

/-- A connected étale algebra has a one-dimensional space of maps from the unit. -/
def IsConnectedEtaleAlgebraObject (k : Type*) [Field k] [Preadditive C] [Linear k C]
    [BraidedCategory C] (A : C) [MonObj A] : Prop :=
  IsEtaleAlgebraObject A ∧ Module.finrank k (𝟙_ C ⟶ A) = 1

/-- A Frobenius algebra whose comultiplication splits multiplication is separable. -/
theorem isSeparable_of_frobenius {A : C} [MonObj A] [ComonObj A]
    (h : IsFrobeniusAlgebraObject A) (special : ComonObj.comul (X := A) ≫ μ[A] = 𝟙 A) :
    IsSeparableAlgebraObject A := ⟨_, h, special⟩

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
