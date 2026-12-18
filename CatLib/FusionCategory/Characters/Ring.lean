/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:50:46 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Independence
public import CatLib.CategoryTheory.LinearAdjunction

/-! # The character algebra inside the central endomorphism ring -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

/-- Shimizu 3.8. We use the central endomorphism ring as the model of
the convolution algebra. Its elements correspond linearly to class functions. -/
def classFunctionEquiv :
    End (I.obj (𝟙_ C)) ≃ₗ[k] ((I.obj (𝟙_ C)).1 ⟶ 𝟙_ C) :=
  End.linearEquiv.trans (LinearAdjunction.homEquiv k a _ _)

theorem classFunctionEquiv_apply (f : End (I.obj (𝟙_ C))) :
    classFunctionEquiv k a f = f.asHom.f ≫ a.counit.app (𝟙_ C) := rfl

/-- Formula (3.15) for the product, using the central comonad. -/
theorem classFunctionEquiv_mul (f g : End (I.obj (𝟙_ C))) :
    classFunctionEquiv k a (f * g) = (a.unit.app (I.obj (𝟙_ C))).f ≫
      (I.map (classFunctionEquiv k a g)).f ≫ classFunctionEquiv k a f := by
  have hg : a.unit.app (I.obj (𝟙_ C)) ≫ I.map (classFunctionEquiv k a g) = g.asHom :=
    (a.homEquiv _ _).apply_symm_apply g.asHom
  rw [classFunctionEquiv_apply k a f, ← assoc, ← Center.comp_f, hg, ← assoc]
  rfl

variable (p : PivotalStructure C)

/-- An internal character transposed under the center adjunction. -/
def characterEnd (X : C) : End (I.obj (𝟙_ C)) :=
  (classFunctionEquiv k a).symm (internalCharacter k a p X)

@[simp] theorem characterEnd_apply (X : C) :
    classFunctionEquiv k a (characterEnd k a p X) = internalCharacter k a p X :=
  LinearEquiv.apply_symm_apply ..

/-- Shimizu 3.10. Multiplication has the same order as tensor product. -/
theorem characterEnd_tensor (X Y : C) :
    characterEnd k a p (X ⊗ Y) = characterEnd k a p X * characterEnd k a p Y := by
  apply (classFunctionEquiv k a).injective
  rw [characterEnd_apply, classFunctionEquiv_apply]
  change transfer p (X ⊗ Y) _ _ =
    ((characterEnd k a p Y).asHom.f ≫ (characterEnd k a p X).asHom.f) ≫ a.counit.app _
  rw [assoc, ← classFunctionEquiv_apply, characterEnd_apply, transfer_tensor]
  have h := characterEnd_apply k a p Y
  rw [classFunctionEquiv_apply] at h
  unfold internalCharacter at h ⊢
  rw [← h, transfer_precomp]

/-- The ring map out of the exact Grothendieck ring before scalar extension. -/
def characterRingHom : GrothendieckRing C →+* End (I.obj (𝟙_ C)) :=
  GrothendieckRing.lift (characterEnd k a p)
    (fun e => congrArg (classFunctionEquiv k a).symm (transfer_iso p e _ _))
    (fun S h => by unfold characterEnd internalCharacter; rw [transfer_shortExact p _ _ S h, map_add])
    (characterEnd_tensor k a p)
    (by
      apply (classFunctionEquiv k a).injective
      rw [characterEnd_apply, internalCharacter, transfer_unit_general, classFunctionEquiv_apply]
      exact (id_comp _).symm)

def extendCharacterScalars {R A : Type*} [Ring R] [Ring A] [Algebra k A] (f : R →+* A) :
    k ⊗[ℤ] R →ₐ[k] A :=
  Algebra.TensorProduct.lift (Algebra.ofId k _) f.toIntAlgHom
    (fun x y => Algebra.commutes x (f y))

private theorem extend_of {R A : Type*} [Ring R] [Ring A] [Algebra k A] (f : R →+* A) (x : R) :
    extendCharacterScalars k f (1 ⊗ₜ[ℤ] x) = f x := by
  rw [extendCharacterScalars, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

/-- The k-algebra map of Corollaries 4.2 and 4.3. -/
def characterMap : k ⊗[ℤ] GrothendieckRing C →ₐ[k] End (I.obj (𝟙_ C)) :=
  extendCharacterScalars k (characterRingHom k a p)

@[simp] theorem characterMap_of (X : C) :
    characterMap k a p (1 ⊗ₜ[ℤ] GrothendieckRing.of X) = characterEnd k a p X := by
  rw [characterMap, extend_of]
  exact GrothendieckRing.lift_of ..

/-- The character map in the original Hom space of class functions. -/
def classFunctionMap : k ⊗[ℤ] GrothendieckRing C →ₗ[k] ((I.obj (𝟙_ C)).1 ⟶ 𝟙_ C) :=
  (classFunctionEquiv k a).toLinearMap.comp (characterMap k a p).toLinearMap

theorem classFunctionMap_basis (i : SimpleClass C) :
    classFunctionMap k a p ((GrothendieckRing.compositionBasis k).baseChange k i) =
      internalCharacter k a p i.rep := by
  rw [Module.Basis.baseChange_apply, GrothendieckRing.compositionBasis_apply]
  exact (congrArg (classFunctionEquiv k a) (characterMap_of k a p i.rep)).trans
    (characterEnd_apply ..)

/-- The irreducible characters form a basis of the image. -/
theorem classFunctionMap_injective (split : IsSplit k C) :
    Function.Injective (classFunctionMap k a p) := by
  let b := (GrothendieckRing.compositionBasis (C := C) k).baseChange k
  have h : classFunctionMap k a p = b.constr k
      (fun i => internalCharacter k a p i.rep) := by
    apply b.ext
    intro i
    rw [Module.Basis.constr_basis]
    exact classFunctionMap_basis k a p i
  rw [h]
  exact b.injective_constr_of_linearIndependent (internalCharacter_linearIndependent k a p split)

theorem characterMap_injective (split : IsSplit k C) :
    Function.Injective (characterMap k a p) :=
  fun _ _ h => classFunctionMap_injective k a p split (congrArg (classFunctionEquiv k a) h)

end CatLib.FusionCenter
