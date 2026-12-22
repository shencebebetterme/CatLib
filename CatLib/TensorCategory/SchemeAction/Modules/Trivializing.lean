/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:29:13 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Diagrams
public import CatLib.HopfAlgebra.FiniteModuleRep.Cofree

/-! # Evaluation on the trivializing algebra recovers the monad -/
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

variable [FiniteDimensional k H]

def cofreeDual (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [IsMulCommutative H]
    [FiniteDimensional k H] : regular k H ≅ covectors (cofree k H) :=
  isoMk (Module.evalEquiv k H).toModuleIso (fun h g => by
    change H at g
    apply LinearMap.ext
    intro p
    change Module.Dual k H at p
    exact congrArg p ((inferInstance : IsMulCommutative H).is_comm.comm h g))

def atCofree (X : D) : s.shift (cofree k H) X ≅ T.obj X := by
  let := s.comm
  let i := cofreeDual k H
  let j : s.act (covectors (cofree k H)) X ≅ s.act (regular k H) X := {
    hom := s.map i.hom (𝟙 X)
    inv := s.map i.inv (𝟙 X)
    hom_inv_id := by rw [s.compose,Iso.inv_hom_id,id_comp,s.map_id]
    inv_hom_id := by rw [s.compose,Iso.hom_inv_id,id_comp,s.map_id] }
  exact j ≪≫ s.regularIso X

theorem cofree_eval (X : D) :
    (s.atCofree X).hom = s.evaluate (cofree k H) X (cofreeCounit k H) := by
  let := s.comm
  change s.map (cofreeDual k H).hom (𝟙 X) ≫ (s.regularIso X).hom = _
  rw [s.regular_hom,s.map_eval,T.map_id,comp_id]
  rfl

namespace Structure
variable {s} (e : s.Structure X)

def algebraMap : T.obj X ⟶ X :=
  (s.atCofree X).inv ≫ e.α (cofree k H) (cofreeCounit k H)

theorem formula (V : FiniteModuleRep k H) (p : Module.Dual k V.V) :
    e.α V p = s.evaluate V X p ≫ e.algebraMap := by
  let f := toCofree k H V p
  have r : (cofreeCounit k H).comp f.hom.hom = p := (cofreeEquiv k H V).apply_symm_apply p
  have h := e.natural f (cofreeCounit k H)
  rw [r] at h
  have w : s.shiftParam f X ≫ (s.atCofree X).hom = s.evaluate V X p := by
    rw [s.cofree_eval,s.shift_param,r]
  rw [← h,← w,assoc,algebraMap,Iso.hom_inv_id_assoc]

theorem unit_law : T.η.app X ≫ e.algebraMap = 𝟙 X := by
  have h := e.unit
  rw [e.formula,← cancel_epi (s.shiftUnit X).inv,s.evaluate_unit_assoc,Iso.inv_hom_id] at h
  exact h

theorem mul_law : T.μ.app X ≫ e.algebraMap = T.map e.algebraMap ≫ e.algebraMap := by
  have h := e.mul (cofree k H) (cofree k H) (cofreeCounit k H) (cofreeCounit k H)
  rw [e.formula,e.formula,s.evaluate_product_assoc,s.shift_map_assoc,T.map_comp,assoc,
    ← s.cofree_eval,← s.cofree_eval] at h
  exact (cancel_epi (T.map (s.atCofree X).hom)).mp
    ((cancel_epi (s.atCofree _).hom).mp h)

def algebra : T.Algebra := ⟨X,e.algebraMap,e.unit_law,e.mul_law⟩

end Structure
end Family
end SchemeAction
end CatLib