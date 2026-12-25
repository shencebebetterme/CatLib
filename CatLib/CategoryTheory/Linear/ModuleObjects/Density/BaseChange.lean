/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:29:29 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Coefficients
public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Restriction
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.ExtensionLift
public import CatLib.CategoryTheory.Linear.ModuleObjects.Abelian


/-! # Base change for all cochain algebras of a right exact functor

The categories need finite biproducts and cokernels. The output category
need not carry any tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
open CatLib.TensorNerve
open scoped TensorProduct

section
variable {A B : Type*} [Category* A] [Category* B]

def preEnd (R : A ⥤ B) (T : B ⥤ D) (h : Function.Bijective (pre R T T)) :
    End T ≃ₐ[k] End (R ⋙ T) where
  toFun s := .of (pre R T T s.asHom)
  invFun t := .of ((Equiv.ofBijective _ h).symm t.asHom)
  left_inv _ := End.ext ((Equiv.ofBijective _ h).symm_apply_apply _)
  right_inv _ := End.ext ((Equiv.ofBijective _ h).apply_symm_apply _)
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

end

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k] (n : ℕ)

/-- Total products on diagrams of free inputs. -/
def compare :
    total F (Fin (n+1)) ⋙ extension k K D ≅
      Diagram.map (extension k K C) (Fin (n+1)) ⋙ total (lift k K F) (Fin (n+1)) :=
  CategoryTheory.Functor.isoWhiskerLeft
    (Diagram.interval C (bot_le : (⊥ : Fin (n+1)) ≤ ⊤)) (freeComparison k K F)

variable [PreservesFiniteColimits F]

/-- Restriction along the unit of scalar extension is an algebra isomorphism. -/
def restrictEnd :
    Cochains (lift k K F) (Fin (n+1)) ≃ₐ[k]
    End (Diagram.map (extension k K C) (Fin (n+1)) ⋙ total (lift k K F) (Fin (n+1))) := by
  have := finiteColimits C
  exact preEnd _ _ (pre_total n _ _)

/-- Proposition 3 for finite projective commutative coefficients, degree by degree. -/
def cochainEquiv :
    K ⊗[k] Cochains F (Fin (n+1)) ≃ₐ[k] Cochains (lift k K F) (Fin (n+1)) :=
  (freeBase k K (total F (Fin (n+1)))).trans
    ((endAlgEquivOfIso k (compare k K F n)).trans (restrictEnd k K F n).symm)

omit [HasFiniteBiproducts D] [HasCokernels D] in
theorem cochain_ext {s t : Cochains (lift k K F) (Fin (n+1))}
    (h : ∀ X : Strings C n, s.asHom.app (Diagram.image (extension k K C) X) =
      t.asHom.app (Diagram.image (extension k K C) X)) : s = t :=
  (restrictEnd k K F n).injective (End.ext (NatTrans.ext (funext h)))

/-- Evaluation on a diagram obtained by extension of scalars. -/
theorem cochainEquiv_free (a : K) (s : Cochains F (Fin (n+1))) (X : Strings C n) :
    (freeIso k K F (X.edge (bot_le : ⊥ ≤ ⊤))).hom ≫
        (cochainEquiv k K F n (a ⊗ₜ[k] s)).asHom.app (Diagram.image (extension k K C) X) =
      ((extension k K D).map (s.asHom.app X) ≫ mul (free _) a) ≫
        (freeIso k K F (X.edge (bot_le : ⊥ ≤ ⊤))).hom := by
  have e : restrictEnd k K F n (cochainEquiv k K F n (a ⊗ₜ[k] s)) =
      endAlgEquivOfIso k (compare k K F n) (freeBase k K _ (a ⊗ₜ[k] s)) :=
    (restrictEnd k K F n).apply_symm_apply _
  have w := NatTrans.congr_app (congrArg End.asHom e) X
  let i := freeIso k K F (X.edge (bot_le : ⊥ ≤ ⊤))
  change (cochainEquiv k K F n (a ⊗ₜ[k] s)).asHom.app (Diagram.image (extension k K C) X) =
    i.inv ≫ ((extension k K D).map (s.asHom.app X) ≫ mul (free _) a) ≫ i.hom at w
  rw [w]
  exact (i.hom_inv_id_assoc _)

/-- On the generating column, multiply by the coefficient after applying
the original endomorphism. -/
theorem cochainEquiv_gen (a : K) (s : Cochains F (Fin (n+1))) (X : Strings C n) :
    F.map (gen k K (X.edge (bot_le : ⊥ ≤ ⊤))) ≫
        hom ((cochainEquiv k K F n (a ⊗ₜ[k] s)).asHom.app (Diagram.image (extension k K C) X)) =
      s.asHom.app X ≫ F.map ((p k K).ι (X.edge (bot_le : ⊥ ≤ ⊤)) a) := by
  rw [← gen_freeIso, assoc, ← hom_comp, cochainEquiv_free,
    hom_comp, hom_comp, assoc, gen_map_assoc, gen_mul_assoc]
  exact congrArg (s.asHom.app X ≫ ·) (ι_freeIso k K F _ a)

end CatLib.ModuleObjects.Density
