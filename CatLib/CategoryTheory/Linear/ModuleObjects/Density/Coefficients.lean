/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:28:42 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Endomorphisms


/-! # Inverting scalar extension on diagram endomorphisms
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  {J : Type*} [Category* J]
open scoped TensorProduct

variable (k K) (T : J ⥤ C)

@[reassoc] theorem projection (X Y : C) (f : X ⟶ Y) (l : K →ₗ[k] k) :
    hom ((extension k K C).map f) ≫ (p k K).π Y l = (p k K).π X l ≫ f :=
  (p k K).map_π f l

theorem coeff_natural (s : End (T ⋙ extension k K C)) (i : Fin (p k K).n)
    {X Y : J} (f : X ⟶ Y) :
    T.map f ≫ coeff k K (s.asHom.app Y) i = coeff k K (s.asHom.app X) i ≫ T.map f := by
  have h := congrArg hom (s.asHom.naturality f)
  simp only [CategoryTheory.Functor.comp_map, hom_comp] at h
  unfold coeff
  rw [← assoc, ← gen_map, assoc, ← assoc (hom _), h, assoc, projection, assoc, assoc]

/-- Entries are themselves endomorphisms of the original diagram. -/
def entry (i : Fin (p k K).n) : End (T ⋙ extension k K C) →ₗ[k] End T where
  toFun s := .of {
    app X := coeff k K (s.asHom.app X) i
    naturality _ _ f := coeff_natural k K T s i f }
  map_add' s t := by
    apply End.ext
    apply NatTrans.ext
    funext X
    change coeff k K (s.asHom.app X + t.asHom.app X) i = _ + _
    rw [coeff, hom_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl
  map_smul' r s := by
    apply End.ext
    apply NatTrans.ext
    funext X
    change coeff k K (r • s.asHom.app X) i = r • _
    rw [coeff, hom_smul, Linear.smul_comp, Linear.comp_smul]
    rfl

theorem entry_tmul (a : K) (s : End T) (i : Fin (p k K).n) :
    entry k K T i (change k K T (a ⊗ₜ[k] s)) = (p k K).coord i a • s := by
  apply End.ext
  apply NatTrans.ext
  funext X
  change coeff k K ((change k K T (a ⊗ₜ[k] s)).asHom.app X) i =
    (p k K).coord i a • s.asHom.app X
  rw [change_tmul, coeff, hom_comp, assoc, gen_map_assoc, gen_mul_assoc,
    DualFamily.ι_π, Linear.comp_smul, comp_id]

def inverseChange : End (T ⋙ extension k K C) →ₗ[k] K ⊗[k] End T :=
  ∑ i, (TensorProduct.mk k K (End T) ((p k K).vector i)).comp (entry k K T i)

theorem inverseChange_apply (s : End (T ⋙ extension k K C)) :
    inverseChange k K T s = ∑ i, (p k K).vector i ⊗ₜ[k] entry k K T i s := by
  rw [inverseChange, LinearMap.sum_apply]
  rfl

theorem inverseChange_change (x : K ⊗[k] End T) :
    inverseChange k K T (change k K T x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a s =>
    rw [inverseChange_apply]
    simp_rw [entry_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, DualFamily.total]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem change_inverseChange (s : End (T ⋙ extension k K C)) :
    change k K T (inverseChange k K T s) = s := by
  apply End.ext
  apply NatTrans.ext
  funext X
  simp only [inverseChange_apply, map_sum, End.sum_asHom, NatTrans.app_sum, change_tmul]
  exact (expand k K (s.asHom.app X)).symm

/-- Finite projective scalar extension of an arbitrary diagram commutes
with its entire endomorphism algebra. The indexing category is unrestricted. -/
def freeBase : K ⊗[k] End T ≃ₐ[k] End (T ⋙ extension k K C) where
  __ := change k K T
  invFun := inverseChange k K T
  left_inv := inverseChange_change k K T
  right_inv := change_inverseChange k K T

theorem freeBase_tmul (a : K) (s : End T) (X : J) :
    (freeBase k K T (a ⊗ₜ[k] s)).asHom.app X =
      (extension k K C).map (s.asHom.app X) ≫ mul (free (T.obj X)) a := rfl

end CatLib.ModuleObjects.Density
