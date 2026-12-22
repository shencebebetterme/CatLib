/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:22:56 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Ordinary

/-! # Evaluation identities for the ordinary action -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category.{u} D] [TensorCategory k D]
  {T : Monad D} [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor
open scoped TensorProduct
variable {H : Type u} [Ring H] [HopfAlgebra k H]
variable {V W : FiniteModuleRep k H} (s : Family k H T)
namespace Family
open FiniteModuleRep Preadditive
variable {X Y : D}

open MonoidalLeftAction
open scoped MonoidalLeftAction
variable [FiniteAbelianCategory k D]

def tensorFunctional (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    Module.Dual k (V ⊗ W).V := TensorProduct.dualDistribEquiv k V.V W.V (p ⊗ₜ[k] q)

def unitFunctional (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] :
    Module.Dual k (𝟙_ (FiniteModuleRep k H)).V := LinearMap.id (R := k) (M := k)

@[reassoc] theorem evaluate_unit (X : D) :
    (s.shiftUnit X).inv ≫ s.evaluate (𝟙_ _) X (unitFunctional k H) = T.η.app X := by
  let := s.comm
  rw [Iso.inv_comp_eq,s.shift_unit,assoc]
  have h : (s.unitor X).hom ≫ T.η.app X = s.ev (𝟙_ _) X (1 : k) := by
    rw [← cancel_epi (s.unitor X).inv,Iso.inv_hom_id_assoc,s.unitor_inv,one_smul]
  rw [h,s.map_eval,T.map_id,comp_id]
  have p : (covectorUnit k H).hom.hom.hom (1 : k) = unitFunctional k H := by
    exact LinearMap.ext fun (a : k) => mul_one a
  rw [p]
  rfl

@[reassoc] theorem evaluate_product (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    (s.shiftAssoc V W X).inv ≫ s.evaluate (V ⊗ W) X (tensorFunctional p q) =
      s.evaluate V (s.shift W X) p ≫ T.map (s.evaluate W X q) ≫ T.μ.app X := by
  let := s.comm
  rw [Iso.inv_comp_eq,s.shift_assoc,assoc]
  have h := (Iso.inv_comp_eq (s.distributor (covectors V) (covectors W) X)).mp
    (s.distributor_inv (V := covectors V) (W := covectors W) p q)
  change _ = s.map _ _ ≫ (s.distributor (covectors V) (covectors W) X).hom ≫
    s.ev (covectors V) _ p ≫ T.map (s.ev (covectors W) X q) ≫ _
  rw [← h,s.map_eval,T.map_id,comp_id]
  rfl

/-- Equivariant structure in the notation of §3.2, indexed by functionals
on the underlying vector spaces of ordinary finite H-modules. -/
@[ext] structure Structure (X : D) where
  α (V : FiniteModuleRep k H) : Module.Dual k V.V →ₗ[k] (s.shift V X ⟶ X)
  natural {V W : FiniteModuleRep k H} (f : V ⟶ W) (q : Module.Dual k W.V) :
    s.shiftParam f X ≫ α W q = α V (q.comp f.hom.hom)
  unit : α (𝟙_ _) (unitFunctional k H) = (s.shiftUnit X).hom
  mul (V W : FiniteModuleRep k H) (p : Module.Dual k V.V) (q : Module.Dual k W.V) :
    (s.shiftAssoc V W X).inv ≫ α (V ⊗ W) (tensorFunctional p q) =
      s.shiftMap V (α W q) ≫ α V p

def structureOf (M : T.Algebra) : s.Structure M.A where
  α V := (Linear.rightComp k _ M.a).comp (s.evaluate V M.A)
  natural f w := s.shift_param_assoc f w M.a
  unit := by
    change s.evaluate _ _ _ ≫ M.a = _
    rw [← cancel_epi (s.shiftUnit M.A).inv,Iso.inv_hom_id,s.evaluate_unit_assoc,M.unit]
  mul V W v w := by
    simp only [LinearMap.comp_apply,Linear.rightComp_apply]
    rw [s.evaluate_product_assoc,s.shift_map_assoc,T.map_comp,assoc,M.assoc]

end Family
end SchemeAction
end CatLib