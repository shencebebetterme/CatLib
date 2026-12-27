/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:18:49 +08:00
-/
import CatLib.CategoryTheory.Linear.Boundary.Classification

/-! # Moore–Segal classification without characteristic restrictions -/

open CategoryTheory Limits Module CatLib Frobenius
universe v
variable {k : Type} [Field k] [IsAlgClosed k] {B : Type*} [Category.{v} B] [Preadditive B]
  [Linear k B] {C : Type*} [CommRing C] [Algebra k C] [FiniteDimensional k C]
  [IsSemisimpleRing C] {θC : C →ₗ[k] k} (H : BoundaryTheory θC B) (hH : H.IsMaximal)

include hH in
example : Nonempty (B ≌ (Points C → FGModuleCat.{v} k)) := by
  obtain ⟨⟨S,hs⟩, h⟩ := H.equivalence_vectorBundles hH
  obtain ⟨E, _⟩ := h S hs
  exact ⟨E⟩

include hH in
example (S : Points C → B) (hs : ∀ x, H.toEnd (S x) x.val = 1 ∧ HasScalarEnd k (S x))
    (W : Points C → FGModuleCat.{v} k) :
    haveI := hH.hasFiniteBiproducts
    haveI := (exists_points_product k C).1
    Nonempty ((homFamilyFunctor S (fun i => H.finite (S i))).obj
      (⨁ fun p : Σ x, Fin (finrank k (W x)) => S p.1) ≅ W) := by
  obtain ⟨E,hE,_,h⟩ := (H.equivalence_vectorBundles hH).2 S fun i =>
    ⟨(hs i).1, (HasScalarEnd.iff_nonempty_algEquiv _).mp (hs i).2⟩
  obtain ⟨e⟩ := h W _ (fun i => Module.finBasis k (W i))
  rw [← hE]
  exact ⟨E.functor.mapIso e.symm ≪≫ E.counitIso.app W⟩

#print axioms BoundaryTheory.isSemisimpleRing_end
#print axioms BoundaryTheory.generators
#print axioms BoundaryTheory.equivalence_vectorBundles
