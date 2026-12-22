/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 08:15:13 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Modules.Equivariance

/-! # Equivariantization in covector coordinates is the category of algebras -/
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

namespace Equivariant

variable {s} [FiniteDimensional k H] (e : s.Equivariant X)

theorem unit_law : T.η.app X ≫ e.algebraMap = 𝟙 X := by
  have h := e.unit
  rw [e.formula,← cancel_epi (s.unitor X).inv,s.unitor_inv_assoc,one_smul,Iso.inv_hom_id] at h
  exact h

theorem mul_law : T.μ.app X ≫ e.algebraMap = T.map e.algebraMap ≫ e.algebraMap := by
  let R := regular k H
  have h := e.mul R R (1 : H) (1 : H)
  rw [e.formula,e.formula,s.distributor_inv_assoc,s.map_eval_assoc,T.map_comp,assoc] at h
  change s.ev R _ (1 : H) ≫ T.map (s.ev R X (1 : H)) ≫ _ =
    s.ev R _ (1 : H) ≫ T.map (s.ev R X (1 : H)) ≫ _ at h
  dsimp only [R] at h
  rw [← s.regular_hom,← s.regular_hom] at h
  exact (cancel_epi (T.map (s.regularIso X).hom)).mp
    ((cancel_epi (s.regularIso _).hom).mp h)

def algebra : T.Algebra := ⟨X,e.algebraMap,e.unit_law,e.mul_law⟩

end Equivariant

theorem equivariant_algebra (e : s.Equivariant X) :
    let _ := s.finite
    s.equivariant e.algebra = e := by
  let := s.finite
  apply Equivariant.ext
  funext V
  exact LinearMap.ext fun v => (e.formula V v).symm

theorem algebra_equivariant (M : T.Algebra) :
    let _ := s.finite
    (s.equivariant M).algebra = M := by
  let := s.finite
  have q : (s.equivariant M).algebraMap = M.a := by
    change (s.regularIso M.A).inv ≫ s.ev _ _ (1 : H) ≫ M.a = _
    rw [s.regular_ev_assoc,s.one,id_comp]
  obtain ⟨A,a,b,c⟩ := M
  simp only [Equivariant.algebra,q]

/-- For fixed underlying objects this equivalence leaves each morphism unchanged. -/
theorem intertwines (M N : T.Algebra) (f : M.A ⟶ N.A) :
    (∀ (V : FiniteModuleRep k H) (v : V.V),
      s.map (𝟙 V) f ≫ (s.equivariant N).α V v = (s.equivariant M).α V v ≫ f) ↔
    T.map f ≫ N.a = M.a ≫ f := by
  simp only [equivariant,LinearMap.comp_apply,Linear.rightComp_apply,map_eval_assoc,assoc]
  constructor
  · let := s.finite
    intro h
    apply (cancel_epi (s.regularIso M.A).hom).mp
    rw [s.regular_hom]
    exact h (regular k H) (1 : H)
  · intro h V v
    rw [h]
    rfl

end Family
end SchemeAction
end CatLib