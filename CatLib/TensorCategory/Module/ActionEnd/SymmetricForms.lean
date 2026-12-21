/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:34:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Ext
public import CatLib.TensorCategory.Module.ActionEnd.Nakayama
public import CatLib.TensorCategory.Module.ActionEnd.Order
public import CatLib.TensorCategory.Module.ActionEnd.ClassFunctions

/-! # Symmetric forms and Hochschild homology via the second adjunction -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v
variable (k : Type v) [Field k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [IsAlgClosed k]
    (ex : IsExactModuleAction C M)
local notation "R" => RightExactLinearFunctor k M M
local notation "A" => action k C M
local notation "U" => right k C M

open Abelian
attribute [local instance] ProjectiveEvaluation.abelian
local notation "N" => nakayama (k := k) ex
local notation "I" => identity k C M

section
variable {B : Type*} [Category* B] [Abelian B] [Linear k B] {X Y Z : B}

def vanishing {W : B} (i : W ⟶ X) (Z : B) : Submodule k (X ⟶ Z) :=
  LinearMap.ker (Linear.leftComp k Z i)

/-- The functions on a quotient, viewed as functions vanishing on its kernel. -/
def quotientForms (q : X ⟶ Y) [Epi q] (Z : B) : (Y ⟶ Z) ≃ₗ[k] vanishing k (kernel.ι q) Z := by
  let f : (Y ⟶ Z) →ₗ[k] vanishing k (kernel.ι q) Z :=
    (Linear.leftComp k Z q).codRestrict _ (fun g => (kernel.condition_assoc q g).trans (zero_comp ..))
  apply LinearEquiv.ofBijective f
  refine ⟨fun g h e => (cancel_epi q).mp (congrArg Subtype.val e),fun g => ?_⟩
  have h : kernel.ι q ≫ g.val = 0 := g.property
  exact ⟨Abelian.epiDesc q g.val h,Subtype.ext (Abelian.comp_epiDesc _ _ _)⟩
end

/-- Symmetric forms in Definition 6.6, using the second adjoint model of N.
The identification with the Nakayama functor uses a trivialization of S. -/
def forms (F : R) : ((U).obj F ⟶ 𝟙_ C) ≃ₗ[k] (F ⟶ N) :=
  (LinearAdjunction.homEquiv k (secondAdj k C M ex) F (𝟙_ C)).symm

def classForms : ClassFunctions k C M ≃ₗ[k] (I ⟶ N) :=
  forms k C M ex I

/-- The comparison for every quotient of the identity, including all
Loewy truncations. The target is the vanishing subspace of Definition 6.6. -/
def layerForms {F : R} (q : I ⟶ F) [Epi q] :
    ((U).obj F ⟶ 𝟙_ C) ≃ₗ[k] vanishing k (kernel.ι q) N :=
  (forms k C M ex F).trans (quotientForms k q N)

theorem layerForms_natural {F : R} (q : I ⟶ F) [Epi q] (x : (U).obj F ⟶ 𝟙_ C) :
    (layerForms k C M ex q x).val = classForms k C M ex ((U).map q ≫ x) :=
  ((secondAdj k C M ex).homEquiv_naturality_left q x).symm

section
variable (P : ObjectProperty M) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts]

/-- Theorem 6.9 on any topologizing subcategory. -/
def subcategoryForms :
    ((subcategoryEnd k C P).X ⟶ 𝟙_ C) ≃ₗ[k] vanishing k (kernel.ι (quotient k P)) N :=
  layerForms k C M ex (quotient k P)

theorem subcategoryForms_natural (x : (subcategoryEnd k C P).X ⟶ 𝟙_ C) :
    (subcategoryForms k C M ex P x).val = classForms k C M ex (reduction k C P ≫ x) :=
  layerForms_natural k C M ex (quotient k P) x
end

universe w z
variable [HasExt.{w} C] [HasExt.{z} (RightExactLinearFunctor k M M)]

/-- Equation (7.4) with the second right adjoint at the unit. -/
def homology (n : ℕ) :
    Module.Dual k (Ext.{z} I N n) ≃ₗ[k]
      Module.Dual k (Ext.{w} ((U).obj I) (𝟙_ C) n) :=
  (extRight k C M ex I (𝟙_ C) n).dualMap

variable {k C M} {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    (j : 𝟭 M ≅ Serre.relative h ex)

/-- Corollary 7.5 (7.4), including the projective duality identifying N. -/
def hochschildHomology (j : 𝟭 M ≅ Serre.relative h ex) :
    Σ F : R, NakayamaDuality F ×
      (∀ n : ℕ, Module.Dual k (Ext.{z} I F n) ≃ₗ[k]
        Module.Dual k (Ext.{w} ((U).obj I) (𝟙_ C) n)) :=
  ⟨N,nakayamaDuality h ex j,homology k C M ex⟩

end CatLib.ActionEnd
