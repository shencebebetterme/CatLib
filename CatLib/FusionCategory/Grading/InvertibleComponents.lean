/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:38:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentAssociator
public import CatLib.TensorCategory.Module.RestrictedProduct
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Invertible bimodule categories from a faithful grading

In a faithfully graded fusion category, tensor multiplication realizes
`C_g ⊠_{C₁} C_h ≃ C_{gh}` with both outer actions. Thus `C_{g⁻¹}`
is a two-sided inverse for `C_g`. These realizations use the actual
bifunctor `(m,n) ↦ m ⊗ n`, also when specifying the output degree
by an equality such as `gg⁻¹ = 1`.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
Theorem 6.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe vT uT u v
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

variable (hf : γ.IsFaithful)

/-- For every `gh = l`, the product `C_g ⊠_{C₁} C_h` is realized by
`C_l`, with its inherited left and right actions. -/
def componentProductTo {g h l : G} (e : g*h = l) :
    BimoduleTensorProduct.{vT,uT} k (γ.Component 1) (γ.Component 1) (γ.Component 1)
      (γ.Component g) (γ.Component h) (γ.Component l) := by
  let (X : γ.Component l) := projective_of_semisimple (γ.componentSemisimple l) X
  have rex : rightExactBilinear k (γ.Component g) (γ.Component h) (γ.Component l)
      (γ.balancedTensorTo e).toFunctor := by
    subst l
    exact γ.balancedTensor_rightExact g h
  have dense : ∀ X : γ.Component l, ∃ z : γ.Component g × γ.Component h,
      Nonempty (Retract X ((γ.balancedTensorTo e).toFunctor.obj z)) := by
    subst l
    intro X
    obtain ⟨m,n,p⟩ := γ.exists_retract_balancedTensor hf g h X
    exact ⟨(m,n),p⟩
  exact RestrictedTensor.bimoduleProduct k (γ.component k C 1) (γ.component k C g)
    (γ.component k C h) (γ.component k C l) (fun hm hn => e ▸ γ.tensor_support hm hn)
    γ.neutral_rightDual_tensor rex dense

/-- Tensor product of any two components is universal for balanced
right-exact bilinear functors and respects the two outer actions. -/
abbrev componentProduct (g h : G) :
    BimoduleTensorProduct.{vT,uT} k (γ.Component 1) (γ.Component 1) (γ.Component 1)
      (γ.Component g) (γ.Component h) (γ.Component (g*h)) :=
  γ.componentProductTo hf rfl

/-- The pairing on homogeneous objects is the original tensor product. -/
@[simp] theorem componentProductTo_obj {g h l : G} (e : g*h = l)
    (m : γ.Component g) (n : γ.Component h) :
    ((γ.componentProductTo.{vT,uT} hf e).tensor.obj.toFunctor.obj (m,n)).obj =
      m.obj ⊗ n.obj := rfl

/-- Multiplications in degrees `(g,g⁻¹)` and `(g⁻¹,g)` give the two
regular bimodule categories. -/
def componentInversePair (g : G) :
    InverseBimoduleCategories.{vT,uT} k (γ.Component 1) (γ.Component 1)
      (γ.Component g) (γ.Component g⁻¹) where
  left := γ.componentProductTo hf (mul_inv_cancel g)
  right := γ.componentProductTo hf (inv_mul_cancel g)

/-- Every component represents an invertible bimodule with explicit inverse `C_{g⁻¹}`. -/
def componentRepresentative (g : G) :
    letI := γ.neutralFusionCategory
    InvertibleBimoduleRepresentative.{u,v} k (γ.Component 1) (γ.Component 1) := by
  letI := γ.neutralFusionCategory
  exact ⟨γ.componentBimodule g, γ.componentBimodule g⁻¹, ⟨γ.componentInversePair hf g⟩⟩

/-- The invertible bimodule class `[C_g]` associated with a degree `g`. -/
def componentClass (g : G) :
    letI := γ.neutralFusionCategory
    InvertibleBimoduleClass.{u,v} k (γ.Component 1) (γ.Component 1) := by
  letI := γ.neutralFusionCategory
  exact InvertibleBimoduleClass.of (γ.componentRepresentative hf g)

/-- At the identity element the two actions are the regular tensor actions,
so `[C₁]` is the regular class. -/
theorem componentClass_one :
    letI := γ.neutralFusionCategory
    γ.componentClass hf 1 = InvertibleBimoduleClass.regular k (γ.Component 1) := by
  let := γ.neutralFusionCategory
  rfl

end CatLib.FusionGrading
