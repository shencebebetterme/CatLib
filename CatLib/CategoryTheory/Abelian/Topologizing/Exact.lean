/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:11:28 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Topologizing.ProjectionFunctor
public import CatLib.CategoryTheory.Abelian.Topologizing.Operations
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Detecting exactness on the summands of an abelian category -/
@[expose] public section
noncomputable section
namespace CatLib.Topologizing.Decomposition
open CategoryTheory Category Limits
open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [Category* M] [Abelian M] {X Y Z : M}
    {ι : Type*} {P : ι → Topologizing M} (D : Decomposition P) (i : ι)

variable {N : Type*} [Category* N] [Abelian N] (F : M ⥤ N) [F.Additive]

instance project_additive : (D.project i).Additive := Functor.additive_of_preserves_binary_products _
local notation "K" i:max => ObjectProperty.ι (Topologizing.obj (P i)) ⋙ F

include D
theorem middle {U V : N} {a : U ⟶ F.obj X} {b : F.obj X ⟶ V}
    (h : ∀ i, (a ≫ F.map (D.out i X)) ≫ F.map (D.inc i X) ≫ b = 0) : a ≫ b = 0 := by
  obtain ⟨s,e⟩ := D.sum X
  have t : a ≫ F.map (∑ i ∈ s, (D.π i).app X) ≫ b = 0 := by
    rw [F.map_sum,Preadditive.sum_comp,Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [← D.out_inc,F.map_comp,assoc,← assoc]
    exact h i
  simpa only [e,F.map_id,id_comp] using t

omit [Abelian N] [F.Additive] in
theorem out_map (f : X ⟶ Y) :
    F.map (D.out i X) ≫ (K i).map ((D.project i).map f) = F.map f ≫ F.map (D.out i Y) := by
  erw [← F.map_comp,← F.map_comp,D.out_natural]

omit [Abelian N] [F.Additive] in
theorem inc_map (f : X ⟶ Y) :
    (K i).map ((D.project i).map f) ≫ F.map (D.inc i Y) = F.map (D.inc i X) ≫ F.map f := by
  erw [← F.map_comp,← F.map_comp,D.inc_natural]

theorem exact_map (S : ShortComplex M)
    (h : ∀ i, ((S.map (D.project i)).map (K i)).Exact) : (S.map F).Exact := by
  rw [ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero]
  apply D.middle F (X := S.X₂)
  intro i
  apply (h i).comp_eq_zero
  · erw [assoc,D.out_map,← assoc,kernel.condition,zero_comp]
  · erw [← assoc,D.inc_map,assoc,cokernel.condition,comp_zero]

theorem mono_map (f : X ⟶ Y) (h : ∀ i, Mono ((K i).map ((D.project i).map f))) :
    Mono (F.map f) := by
  apply Preadditive.mono_of_cancel_zero
  intro Z u e
  rw [← comp_id u]
  apply D.middle F
  intro i
  have t : u ≫ F.map (D.out i X) = 0 := by
    apply (cancel_mono ((K i).map ((D.project i).map f))).mp
    erw [assoc,D.out_map,← assoc,e,zero_comp,zero_comp]
  rw [t,zero_comp]

theorem epi_map (f : X ⟶ Y) (h : ∀ i, Epi ((K i).map ((D.project i).map f))) :
    Epi (F.map f) := by
  apply Preadditive.epi_of_cancel_zero
  intro Z u e
  rw [← id_comp u]
  apply D.middle F
  intro i
  have t : F.map (D.inc i Y) ≫ u = 0 := by
    apply (cancel_epi ((K i).map ((D.project i).map f))).mp
    erw [← assoc,D.inc_map,assoc,e,comp_zero,comp_zero]
  rw [t,comp_zero]

theorem leftExact (h : ∀ i, PreservesFiniteLimits (K i)) : PreservesFiniteLimits F := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
  intro S t
  have a i := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono (K i)).mp (h i)
    _ (t.map_of_exact (D.project i))
  exact ⟨D.exact_map F S (fun i => (a i).1),D.mono_map F S.f (fun i => (a i).2)⟩

theorem rightExact (h : ∀ i, PreservesFiniteColimits (K i)) : PreservesFiniteColimits F := by
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr
  intro S t
  have a i := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi (K i)).mp (h i)
    _ (t.map_of_exact (D.project i))
  exact ⟨D.exact_map F S (fun i => (a i).1),D.epi_map F S.g (fun i => (a i).2)⟩

end CatLib.Topologizing.Decomposition
