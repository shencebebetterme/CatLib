/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:08:06 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightCyclic

/-! # A submodule test for graded simplicity

It suffices to check the graded subspaces. In particular, one can
project onto weights in a graph representation even if the eigenvalues
of the specialized torus do not separate all vertices.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory Module
set_option backward.isDefEq.respectTransparency false

universe u
variable {k ι : Type u} [Field k] {D : Datum k ι} {X Y : WeightModule D}

def GradedSubmodule.range (f : Y ⟶ X) : GradedSubmodule X where
  space := LinearMap.range f.val.hom.hom
  action r _ hx := by
    obtain ⟨x,rfl⟩ := hx
    exact ⟨Y.obj.ρ r x,f.val.comm r x⟩
  graded d _ hx := by
    obtain ⟨x,rfl⟩ := hx
    exact ⟨Y.p.proj d x,(LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (WeightModule.comm f d)) x).symm⟩

theorem simple_iff_submodules (X : WeightModule D) (i : X.Index) :
    Simple X ↔ ∀ (S : GradedSubmodule X) (x : X.obj.V),
      x ∈ S.space → x ≠ 0 → S.space = ⊤ := by
  refine ⟨fun _ S _ hx hn => S.eq_top hx hn, fun h => ?_⟩
  constructor
  intro Y f _
  constructor
  · intro hf e
    have eq : 𝟙 X = 0 := (IsIso.inv_hom_id f).symm.trans
      ((congrArg (fun g => inv f ≫ g) e).trans Limits.comp_zero)
    exact X.p.basis.ne_zero i (congrArg (fun g : X ⟶ X => g.val.hom.hom (X.p.basis i)) eq)
  · intro hf
    have hne : ∃ y, f.val.hom.hom y ≠ 0 := by
      by_contra! hn
      exact hf (hom_ext (FiniteModuleRep.hom_ext (ModuleCat.hom_ext (LinearMap.ext hn))))
    obtain ⟨y,hy⟩ := hne
    have surj : Function.Surjective f.val.hom.hom :=
      LinearMap.range_eq_top.mp (h (GradedSubmodule.range f) _ ⟨y,rfl⟩ hy)
    have : Epi f := by
      constructor
      intro Z g l e
      apply hom_ext
      apply FiniteModuleRep.hom_ext
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      obtain ⟨w,rfl⟩ := surj z
      exact congrArg (fun a : Y ⟶ Z => a.val.hom.hom w) e
    exact isIso_of_mono_of_epi f

end CatLib.QuantumGroup.Lusztig.WeightModule
