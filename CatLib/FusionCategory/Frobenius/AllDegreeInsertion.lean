/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:16:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AllDegreeDifferential

/-! # Proposition 3.1 in every homological degree

An ordinary cycle is a tensor of individual invariant vectors, or a sum
of such tensors, killed by the usual Hochschild differential. Insertion
is injective on chains. Consequently it suffices to give ordinary
representatives of the traced middle bar at the level of chains.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory MonObj Limits HomologicalComplex Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace Hochschild.Bar
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (B : Ind C) [MonObj B] (p : Rotation ℂ (Ind C))
local notation "P" => Bimod.regular (Mon.mk B)
local notation "W" => ordinaryChains B
local notation "K" => invariantComplex B p P
local notation "G" => ordinaryMiddle B
local notation "j" => ordinaryInclusion B
local notation "T" => Functor.mapHomologicalComplex (Rotation.traceFunctor B p) (ComplexShape.down ℕ)
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
    bimodAbelian Rotation.trace_additive

include p in
theorem ordinaryBoundary_comp (n : ℕ) (x : W (n+1+1)) :
    ordinaryBoundary B n (ordinaryBoundary B (n+1) x) = 0 := by
  apply insertChains_injective B n
  rw [insertChains_boundary B p, insertChains_boundary B p, boundary_comp, map_zero]

/-- The classical Hochschild complex of the algebra of unit morphisms.
Rotation enters only in the proof of the square-zero identity. -/
def ordinaryComplex : ChainComplex (ModuleCat ℂ) ℕ :=
  ChainComplex.of W (fun n => ModuleCat.ofHom (ordinaryBoundary B n))
    (fun n => ModuleCat.hom_ext (LinearMap.ext (ordinaryBoundary_comp B p n)))

def insertion : ordinaryComplex B p ⟶ K where
  f n := ModuleCat.ofHom (insertChains B n)
  comm' a b h := by
    have e : b+1 = a := h
    subst a
    simp only [ordinaryComplex, invariantComplex, ChainComplex.of, ChainComplex.of_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (insertChains_boundary B p b x).symm)

theorem insertion_image_all (n : ℕ) (z : ((T).obj G).homology n) :
    homologyMap (traceComparison B p G j) n z ∈
      LinearMap.range (homologyMap (insertion B p) n).hom := by
  let t := traceComparison B p G j
  let f := insertion B p
  let V := shortComplexFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) n
  refine image_of_cycles (V.map t) (V.map f) ?_ z
  intro x hx
  have hs := selected_insertChains B n (t.f n x)
  rw [show t.f n x ≫ selectSlots B P (unitPart B) n = t.f n x from
    trace_middle_fixed B (unitPart B) (unitPart_idem B) (unitPart_mul B) p n x] at hs
  obtain ⟨y,hy⟩ := hs
  refine ⟨y,?_,hy.symm⟩
  let m := (ComplexShape.down ℕ).next n
  change (ordinaryComplex B p).d n m y = 0
  apply insertChains_injective B m
  change f.f m ((ordinaryComplex B p).d n m y) = _
  rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply,
    show f.f n y = t.f n x from hy, ← ModuleCat.comp_apply, t.comm,
    ModuleCat.comp_apply, show ((T).obj G).d n m x = 0 from hx]
  exact map_zero (t.f m).hom

end Hochschild.Bar

end CatLib.Frobenius
