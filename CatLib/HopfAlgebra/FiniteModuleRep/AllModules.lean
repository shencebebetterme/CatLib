/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:58:36 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Basic
public import CatLib.HopfAlgebra.ModuleRep.Basic

/-! # Finite-dimensional representations inside all modules -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

/-- Forget only the proof of finite-dimensionality. -/
def asModuleRep (X : FiniteModuleRep k H) : ModuleRep k H := ⟨X.V, X.ρ⟩

/-- The full inclusion into representations on arbitrary vector spaces. -/
def toAll (k : Type u) (H : Type v) [Field k] [Ring H] [Algebra k H] :
    FiniteModuleRep k H ⥤ ModuleRep k H where
  obj := asModuleRep
  map f := ModuleRep.homMk f.hom f.comm

def fullyFaithfulToAll : (toAll k H).FullyFaithful where
  preimage f := ⟨ModuleRep.linear f, ModuleRep.comm f⟩
  map_preimage _ := ModuleRep.hom_ext rfl

/-- Precisely the finite-dimensional representations occur in the image. -/
theorem exists_toAll_obj_iff (X : ModuleRep k H) :
    (∃ Y : FiniteModuleRep k H, (toAll k H).obj Y = X) ↔ FiniteDimensional k X.V := by
  constructor
  · rintro ⟨Y,rfl⟩
    exact Y.finite
  · intro h
    exact ⟨{ V := X.V, ρ := X.ρ, finite := h }, rfl⟩

end CatLib.FiniteModuleRep
