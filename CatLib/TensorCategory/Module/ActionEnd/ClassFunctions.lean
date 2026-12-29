/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:14:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Algebra
public import CatLib.FusionCategory.Characters.Ring
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence

/-! # Module class functions and Morita duality -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open FusionCenter

section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I) (Z : Center C)

/-- Theorem 5.4. The central Hom space has its usual left module structure
over the endomorphisms of the adjoint object. -/
def phi : (Z.1 ⟶ 𝟙_ C) ≃ₗ[k] (Z ⟶ I.obj (𝟙_ C)) :=
  (LinearAdjunction.homEquiv k a Z (𝟙_ C)).symm

theorem phi_apply (g : Z.1 ⟶ 𝟙_ C) :
    phi k a Z g = a.unit.app Z ≫ I.map g := rfl

/-- Formula (5.1) using the central comonad coaction of Z. -/
def star (f : (I.obj (𝟙_ C)).1 ⟶ 𝟙_ C) (g : Z.1 ⟶ 𝟙_ C) : Z.1 ⟶ 𝟙_ C :=
  (a.unit.app Z).f ≫ (I.map g).f ≫ f

/-- Lemma 5.3. Postcomposition realizes the convolution action. -/
theorem phi_star (f : End (I.obj (𝟙_ C))) (g : Z.1 ⟶ 𝟙_ C) :
    phi k a Z (star k a Z (classFunctionEquiv k a f) g) = f • phi k a Z g := by
  apply (phi k a Z).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = ((phi k a Z g).f ≫ f.asHom.f) ≫ a.counit.app _
  rw [phi_apply, Center.comp_f, assoc, assoc, classFunctionEquiv_apply]
  rfl

theorem star_one (g : Z.1 ⟶ 𝟙_ C) : star k a Z (a.counit.app _) g = g := by
  apply (phi k a Z).injective
  have h := (phi_star k a Z 1 g).trans (one_smul _ _)
  rw [classFunctionEquiv_apply, End.one_asHom, Center.id_f, id_comp] at h
  exact h

theorem star_assoc (f h : (I.obj (𝟙_ C)).1 ⟶ 𝟙_ C) (g : Z.1 ⟶ 𝟙_ C) :
    star k a Z (star k a (I.obj (𝟙_ C)) f h) g = star k a Z f (star k a Z h g) := by
  obtain ⟨u,rfl⟩ := (classFunctionEquiv k a).surjective f
  obtain ⟨v,rfl⟩ := (classFunctionEquiv k a).surjective h
  have e : star k a (I.obj (𝟙_ C)) (classFunctionEquiv k a u) (classFunctionEquiv k a v) =
      classFunctionEquiv k a (u * v) := (classFunctionEquiv_mul k a u v).symm
  apply (phi k a Z).injective
  rw [e, phi_star, phi_star, phi_star, mul_smul]
end

open MonoidalOpposite DualModuleCategory
attribute [local instance] endofunctorMonoidalCategory

variable (k : Type*) [Field k] (C M : Type*) [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

variable [FiniteAbelianCategory k M]
local notation "D" => DualModuleCategory C M k
local notation "L" => curriedActionMop C M
local notation "J" => centerAction (C := C) (M := M) (k := k)

attribute [local instance] actionLeft_preservesFiniteColimits additiveRight

/-- Definition 5.1. -/
abbrev ClassFunctions := (adjoint k C M).1 ⟶ 𝟙_ C

variable [Nonempty (SimpleClass M)]

def moritaHom (Z W : Center C) : (Z ⟶ W) ≃ₗ[k] ((J).obj Z ⟶ (J).obj W) := by
  let := morita k C M
  exact LinearEquiv.ofBijective ((J).mapLinearMap k) ⟨(J).map_injective,(J).map_surjective⟩

variable {I : C ⥤ Center C} (a : Center.forget C ⊣ I)

/-- Module class functions as maps from the canonical algebra of the dual
to the transported canonical algebra of the original category. -/
def moritaClassFunctions {R : D ⥤ Center D} (b : Center.forget D ⊣ R) :
    ClassFunctions k C M ≃ₗ[k] (R.obj (𝟙_ D) ⟶ (J).obj (I.obj (𝟙_ C))) :=
  (phi k a _).trans ((moritaHom k C M _ _).trans
    (Linear.homCongr k (adjointIso k C M b) (Iso.refl _)))

theorem morita_star {R : D ⥤ Center D} (b : Center.forget D ⊣ R)
    (f : End (I.obj (𝟙_ C))) (g : ClassFunctions k C M) :
    moritaClassFunctions k C M a b (star k a (adjoint k C M) (classFunctionEquiv k a f) g) =
      moritaClassFunctions k C M a b g ≫ (J).map f.asHom := by
  let e := adjointIso k C M b
  let Z := adjoint k C M
  have q (t : ClassFunctions k C M) :
      moritaClassFunctions k C M a b t = e.inv ≫ (J).map (phi k a Z t) := by
    change (e.inv ≫ (J).map (phi k a Z t)) ≫ 𝟙 _ = _
    rw [comp_id]
  rw [q, q, phi_star, End.smul_right, Functor.map_comp, assoc]

/-- Theorem 5.12 in the endomorphism-algebra model of Theorem 5.4.
The algebra of class functions on the dual is End of the module adjoint. -/
def dualAlgebra {R : D ⥤ Center D} (b : Center.forget D ⊣ R) :
    End (adjoint k C M) ≃ₐ[k] End (R.obj (𝟙_ D)) := by
  let := morita k C M
  let h := Functor.FullyFaithful.ofFullyFaithful J
  let A := adjoint k C M
  let e : End A ≃ₐ[k] End ((J).obj A) := {
    __ := h.mulEquivEnd A
    map_add' f g := End.ext ((J).map_add (f := f.asHom) (g := g.asHom))
    commutes' r := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      apply End.ext
      change (J).map (r • 𝟙 A) = r • 𝟙 ((J).obj A)
      rw [(J).map_smul, (J).map_id] }
  exact e.trans (endAlgEquivOfIso k (adjointIso k C M b))

end CatLib.ActionEnd
