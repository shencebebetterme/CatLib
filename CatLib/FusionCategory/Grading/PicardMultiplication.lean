/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:39:05 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InvertibleComponents

/-! # Systems of Brauer–Picard multiplications

A normalized system gives categories `M_g` over a fixed fusion category `B`
and universal products `M_g ⊠_B M_h ≃ M_(g*h)` with their two outer actions.
Invertibility follows from the two products with inverse indices. Neither
an associator nor an ambient graded fusion category is needed for this step.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§§6 and 8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable (k G : Type u) [Field k] [Group G] (B : Type (u+1)) [Category.{u} B]
  [FusionCategory k B]

/-- Multiplication in the Brauer–Picard groupoid before the triple-product
comparisons are chosen. The component `M₁` is the regular bimodule category. -/
structure PicardMultiplication where
  piece : G → FiniteSemisimpleBimoduleCategory.{u+1,u} k B B
  one : piece 1 = FiniteSemisimpleBimoduleCategory.regular k B
  product (g h : G) : BimoduleTensorProduct.{u,u+1} k B B B
    (piece g).carrier (piece h).carrier (piece (g*h)).carrier

namespace PicardMultiplication
variable {k G B} (P : PicardMultiplication k G B)

/-- Reindex the output component using `g*h = l`. -/
def productTo {g h l : G} (e : g*h = l) : BimoduleTensorProduct.{u,u+1} k B B B
    (P.piece g).carrier (P.piece h).carrier (P.piece l).carrier := by
  subst l
  exact P.product g h

/-- The inverse-degree product lands in the regular bimodule. -/
def pairing {g h : G} (e : g*h = 1) : BimoduleTensorProduct.{u,u+1} k B B B
    (P.piece g).carrier (P.piece h).carrier B := by
  have p := P.productTo e
  rw [P.one] at p
  exact p

/-- The products at `g,g⁻¹` and `g⁻¹,g` exhibit two-sided inverses. -/
def inversePair (g : G) : InverseBimoduleCategories.{u,u+1} k B B
    (P.piece g).carrier (P.piece g⁻¹).carrier where
  left := P.pairing (mul_inv_cancel g)
  right := P.pairing (inv_mul_cancel g)

/-- The original piece `M_g` is invertible by multiplication with `M_{g⁻¹}`. -/
theorem hasInverse (g : G) : (P.piece g).HasInverse :=
  ⟨P.piece g⁻¹, ⟨P.inversePair g⟩⟩

/-- The class of `M_g` in the set of invertible bimodule categories. -/
def classOf (g : G) : InvertibleBimoduleClass.{u+1,u} k B B :=
  InvertibleBimoduleClass.ofInversePair (P.piece g) (P.piece g⁻¹) (P.inversePair g)

@[simp] theorem classOf_one : P.classOf 1 = InvertibleBimoduleClass.regular k B := by
  let M : InvertibleBimoduleRepresentative k B B :=
    ⟨P.piece 1,P.piece (1 : G)⁻¹,⟨P.inversePair 1⟩⟩
  let N : InvertibleBimoduleRepresentative k B B :=
    ⟨FiniteSemisimpleBimoduleCategory.regular k B,FiniteSemisimpleBimoduleCategory.regular_hasInverse⟩
  exact congrArg InvertibleBimoduleClass.of (show M = N from Subtype.ext P.one)

end PicardMultiplication

namespace FusionGrading
variable {k G} [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (γ : FusionGrading k C G) (hf : γ.IsFaithful)
attribute [local instance] neutralFusionCategory

/-- Every faithful grading gives a normalized Brauer–Picard multiplication. -/
def picardMultiplication : PicardMultiplication k G (γ.Component 1) where
  piece := γ.componentBimodule
  one := rfl
  product := γ.componentProduct hf

@[simp] theorem picardMultiplication_classOf (g : G) :
    (γ.picardMultiplication hf).classOf g = γ.componentClass hf g := rfl

end FusionGrading
end CatLib
