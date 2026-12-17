/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:09:52 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Morphisms from a simple object to a decomposed object

Choose an isomorphism for each copy of the simple source in a decomposition.
Their composites with the summand inclusions form a basis of the Hom space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [Abelian C] [Linear k C] {X Y : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
  {ι : Type*} [Fintype ι] (V : ι → C) [∀ i, Simple (V i)]
  (j : ∀ i, V i ⟶ Y) (p : ∀ i, Y ⟶ V i)
  (diag : ∀ i, j i ≫ p i = 𝟙 _) (off : ∀ i l, i ≠ l → j i ≫ p l = 0)
  (total : ∑ i, p i ≫ j i = 𝟙 Y) (S : Set ι)
  (hit : ∀ i, Nonempty (X ≅ V i) → i ∈ S) (e : ∀ i : S, X ≅ V i.val)

include diag off total hit in
theorem exists_supportedHomBasis :
    ∃ b : Module.Basis S k (X ⟶ Y), ∀ i, b i = (e i).hom ≫ j i.val := by
  classical
  let t (i : S) := (e i).hom ≫ j i.val
  have ind : LinearIndependent k t := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have d := congrArg (fun f => f ≫ p i.val) h
    rw [Preadditive.sum_comp, Finset.sum_eq_single i] at d
    · rw [Linear.smul_comp, show t i = (e i).hom ≫ j i.val from rfl, Category.assoc, diag, Category.comp_id,
        zero_comp] at d
      exact (smul_eq_zero.mp d).resolve_right ((isIso_iff_nonzero _).mp (e i).isIso_hom)
    · intro a _ ne
      have n : a.val ≠ i.val := fun h => ne (Subtype.ext h)
      simp only [t,Linear.smul_comp,Category.assoc,off _ _ n,comp_zero,smul_zero]
    · simp
  have span : ⊤ ≤ Submodule.span k (Set.range t) := by
    intro f _
    rw [← Category.comp_id f, ← total, Preadditive.comp_sum]
    apply Submodule.sum_mem
    intro i _
    rw [← Category.assoc]
    by_cases h : f ≫ p i = 0
    · rw [h,zero_comp]
      exact Submodule.zero_mem _
    let := isIso_of_hom_simple h
    let a : S := ⟨i,hit i ⟨asIso (f ≫ p i)⟩⟩
    obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id k ((f ≫ p i) ≫ (e a).inv)
    have d : f ≫ p i = c • (e a).hom := by
      simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Linear.smul_comp,
        Category.id_comp] using (congrArg (· ≫ (e a).hom) hc).symm
    rw [d,Linear.smul_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  exact ⟨Module.Basis.mk ind span, fun i => Module.Basis.mk_apply ind span i⟩

end CatLib
