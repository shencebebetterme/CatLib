/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:29:49 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Trivializing

/-! # Equivariantization by the ordinary parameter action -/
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

/-- The identification is bijective even before taking isomorphism classes. -/
def objects : T.Algebra ≃ Σ X : D, s.Structure X where
  toFun M := ⟨M.A,s.structureOf M⟩
  invFun e := by
    let := s.finite
    exact e.2.algebra
  left_inv M := by
    let := s.finite
    have q : (s.structureOf M).algebraMap = M.a := by
      change (s.atCofree M.A).inv ≫ s.evaluate _ _ (cofreeCounit k H) ≫ M.a = _
      rw [← s.cofree_eval,Iso.inv_hom_id_assoc]
    obtain ⟨A,a,b,c⟩ := M
    simp only [Structure.algebra,q]
  right_inv e := by
    let := s.finite
    obtain ⟨X,e⟩ := e
    have h : s.structureOf e.algebra = e := by
      apply Structure.ext
      funext V
      exact LinearMap.ext fun v => (e.formula V v).symm
    exact congrArg (Sigma.mk X) h

/-- The same subspace of the ambient Hom space defines both sorts of maps. -/
theorem maps (M N : T.Algebra) (f : M.A ⟶ N.A) :
    (∀ (V : FiniteModuleRep k H) (p : Module.Dual k V.V),
      s.shiftMap V f ≫ (s.structureOf N).α V p = (s.structureOf M).α V p ≫ f) ↔
    T.map f ≫ N.a = M.a ≫ f := by
  simp only [structureOf,LinearMap.comp_apply,Linear.rightComp_apply,shift_map_assoc,assoc]
  constructor
  · let := s.finite
    intro h
    apply (cancel_epi (s.atCofree M.A).hom).mp
    rw [s.cofree_eval]
    exact h (cofree k H) (cofreeCounit k H)
  · intro h V v
    rw [h]

end Family
end SchemeAction
end CatLib