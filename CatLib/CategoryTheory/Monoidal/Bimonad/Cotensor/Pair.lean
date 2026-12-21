/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:11:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Comonoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The coreflexive pair defining a cotensor product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced

abbrev Comodule (H : C) [ComonObj H] := (tensorComonad H).Coalgebra

namespace LaxCentralCoalgebra
variable [ComonObj H] (r : LaxCentralCoalgebra H)

def rightCoaction (M : Comodule H) : M.A ⟶ M.A ⊗ H := M.a ≫ r.s M.A

def first (M N : Comodule H) : M.A ⊗ N.A ⟶ M.A ⊗ H ⊗ N.A :=
  r.rightCoaction M ▷ N.A ≫ (α_ M.A H N.A).hom

def second (M N : Comodule H) : M.A ⊗ N.A ⟶ M.A ⊗ H ⊗ N.A := M.A ◁ N.a

theorem counital (M : Comodule H) : M.a ≫ ε[H] ▷ M.A = (λ_ M.A).inv := by
  rw [← Iso.comp_hom_eq_id,assoc]
  exact M.counit

theorem right_counital (M : Comodule H) : r.rightCoaction M ≫ M.A ◁ ε[H] = (ρ_ M.A).inv := by
  rw [rightCoaction,assoc,r.counit,← assoc,counital,Iso.inv_hom_id_assoc]

instance (M N : Comodule H) : IsCoreflexivePair (r.first M N) (second M N) := by
  apply IsCoreflexivePair.mk' (M.A ◁ (ε[H] ▷ N.A ≫ (λ_ N.A).hom))
  · rw [first,assoc,whiskerLeft_comp,← associator_naturality_middle_assoc,
      ← comp_whiskerRight_assoc,r.right_counital]
    monoidal
  · rw [second,← whiskerLeft_comp,← assoc,counital,Iso.inv_hom_id,whiskerLeft_id]

def Cotensorable : Prop := ∀ M N : Comodule H,
  HasEqualizer (r.first M N) (second M N) ∧
    PreservesLimit (parallelPair (r.first M N) (second M N)) (tensorLeft H)

structure Product (M N : Comodule H) where
  obj : Comodule H
  incl : obj.A ⟶ M.A ⊗ N.A
  condition : incl ≫ r.first M N = incl ≫ second M N
  limit : IsLimit (Fork.ofι incl condition)
  coaction : obj.a ≫ H ◁ incl = incl ≫ M.a ▷ N.A ≫ (α_ H M.A N.A).hom

namespace Product
variable {r : LaxCentralCoalgebra H} {M N : Comodule H} (p : r.Product M N)

instance : Mono p.incl := mono_of_isLimit_fork p.limit

def lift {X : C} (f : X ⟶ M.A ⊗ N.A) (h : f ≫ r.first M N = f ≫ second M N) :
    X ⟶ p.obj.A := p.limit.lift (Fork.ofι f h)

@[reassoc (attr := simp)] theorem fac {X : C} (f : X ⟶ M.A ⊗ N.A)
    (h : f ≫ r.first M N = f ≫ second M N) : p.lift f h ≫ p.incl = f :=
  p.limit.fac (Fork.ofι f h) WalkingParallelPair.zero

def isoOfEq (h : r.first M N = second M N) : p.obj.A ≅ M.A ⊗ N.A where
  hom := p.incl
  inv := p.lift (𝟙 _) (by rw [h])
  hom_inv_id := by rw [← cancel_mono p.incl,assoc,p.fac,comp_id,id_comp]
  inv_hom_id := p.fac _ _

end Product
end LaxCentralCoalgebra
end CatLib.Bimonad
