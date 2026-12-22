/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:14:19 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Regular

/-! # Equivariant structures and evaluation on the regular representation -/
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
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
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

variable [FiniteAbelianCategory k D]

/-- The three equations of §3.2. The space of covectors on each parameter
is itself the underlying vector space of its transposed module. -/
@[ext] structure Equivariant (X : D) where
  α (V : FiniteModuleRep k H) : V.V →ₗ[k] (s.act V X ⟶ X)
  natural {V W : FiniteModuleRep k H} (f : W ⟶ V) (w : W.V) :
    s.map f (𝟙 X) ≫ α W w = α V (f.hom.hom w)
  unit : α (𝟙_ _) (1 : k) = (s.unitor X).hom
  mul (V W : FiniteModuleRep k H) (v : V.V) (w : W.V) :
    (s.distributor V W X).inv ≫ α (V ⊗ W) (v ⊗ₜ[k] w) =
      s.map (𝟙 V) (α W w) ≫ α V v

def equivariant (M : T.Algebra) : s.Equivariant M.A where
  α V := (Linear.rightComp k _ M.a).comp (s.ev V M.A)
  natural f w := by
    simp only [LinearMap.comp_apply,Linear.rightComp_apply]
    rw [map_eval_assoc,T.map_id,id_comp]
  unit := by
    change s.ev _ _ _ ≫ M.a = _
    rw [← cancel_epi (s.unitor M.A).inv,Iso.inv_hom_id,s.unitor_inv_assoc,one_smul,M.unit]
  mul V W v w := by
    simp only [LinearMap.comp_apply,Linear.rightComp_apply]
    rw [s.distributor_inv_assoc,s.map_eval_assoc,T.map_comp,assoc,M.assoc]
    rfl

namespace Equivariant

variable {s} [FiniteDimensional k H] (e : s.Equivariant X)

def algebraMap : T.obj X ⟶ X := (s.regularIso X).inv ≫ e.α (regular k H) (1 : H)

theorem formula (V : FiniteModuleRep k H) (v : V.V) :
    e.α V v = s.ev V X v ≫ e.algebraMap := by
  let f := (QuantumDouble.regularHomEquiv k H V).symm v
  have h : f.hom.hom (1 : H) = v := (QuantumDouble.regularHomEquiv k H V).apply_symm_apply v
  have p := e.natural f (1 : H)
  rw [h] at p
  have q : s.map f (𝟙 X) ≫ (s.regularIso X).hom = s.ev V X v := by
    rw [s.regular_hom,s.map_eval,h,T.map_id,comp_id]
  rw [← p,← q,assoc,algebraMap,Iso.hom_inv_id_assoc]

end Equivariant

end Family
end SchemeAction
end CatLib