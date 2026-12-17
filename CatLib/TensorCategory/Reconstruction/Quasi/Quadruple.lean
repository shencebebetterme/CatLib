/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:26:34 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.AssociatorEvaluation

/-! # Detecting four-tensor identities on fibers

For the pentagon of EGNO 5.12.4, use right-associated tensor products
throughout. Composition of the resulting operators reads from right
to left in a product of elements of the endomorphism algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalCategory.ExternalProduct TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{w} k)
local notation "H" => End F
local notation "T₃" => End F ⊗[k] (End F ⊗[k] End F)
local notation "T₄" => End F ⊗[k] (End F ⊗[k] (End F ⊗[k] End F))

/-- Name the tensor-cube instances locally to keep typeclass search shallow. -/
local instance tripleRing : Ring (End F ⊗[k] (End F ⊗[k] End F)) := inferInstance
local instance tripleAlgebra : Algebra k (End F ⊗[k] (End F ⊗[k] End F)) := inferInstance

/-- The action of four copies of End F on the corresponding external product. -/
def quadEndAlgHom : T₄ →ₐ[k] End (F ⊠ (F ⊠ (F ⊠ F))) :=
  (externalEndAlgHom k F (F ⊠ (F ⊠ F))).comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (tripleEndAlgHom k F))

variable (W X Y Z : C)

local notation "V" => F.obj W ⊗ (F.obj X ⊗ (F.obj Y ⊗ F.obj Z))

def quadApp (t : T₄) : V ⟶ V :=
  (quadEndAlgHom k F t).asHom.app (W, X, Y, Z)

theorem quadApp_mul (a b : T₄) : quadApp k F W X Y Z (a * b) =
    quadApp k F W X Y Z b ≫ quadApp k F W X Y Z a := by
  rw [quadApp, map_mul]
  rfl

theorem quadApp_add (a b : T₄) : quadApp k F W X Y Z (a + b) =
    quadApp k F W X Y Z a + quadApp k F W X Y Z b := by
  rw [quadApp, map_add]
  rfl

theorem quadApp_tmul (a : H) (b : T₃) :
    quadApp k F W X Y Z (a ⊗ₜ[k] b) =
      a.asHom.app W ⊗ₘ (tripleEndAlgHom k F b).asHom.app (X, Y, Z) := by
  rw [quadApp, quadEndAlgHom, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    externalEndAlgHom_tmul_app, AlgHom.id_apply]

theorem quadApp_pure (a b c d : H) :
    quadApp k F W X Y Z (a ⊗ₜ[k] (b ⊗ₜ[k] (c ⊗ₜ[k] d))) =
      a.asHom.app W ⊗ₘ (b.asHom.app X ⊗ₘ (c.asHom.app Y ⊗ₘ d.asHom.app Z)) := by
  rw [quadApp_tmul, tripleEndAlgHom_tmul_app]

theorem quadApp_apply (t : T₄) (w : F.obj W) (x : F.obj X) (y : F.obj Y) (z : F.obj Z) :
    TensorProduct.map (endEvaluation F W w) (TensorProduct.map (endEvaluation F X x)
      (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z))) t =
    (quadApp k F W X Y Z t).hom (w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z))) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.map_tmul, tripleEndAlgHom_apply, quadApp_tmul]
    rfl
  | add a b ha hb => rw [map_add, ha, hb, quadApp_add]; rfl

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

/-- Test the pentagon at the universal vector of a corepresenting object. -/
theorem quad_ext {a b : T₄}
    (h : ∀ W X Y Z, quadApp k F W X Y Z a = quadApp k F W X Y Z b) : a = b := by
  obtain ⟨P, v, hv⟩ := exists_bijective_evaluation k F
  apply (TensorProduct.map_bijective hv
    (TensorProduct.map_bijective hv (TensorProduct.map_bijective hv hv))).injective
  rw [quadApp_apply, quadApp_apply, h]

end CatLib.FiberEnd
