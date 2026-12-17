/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:07:44 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite-dimensional natural transformation spaces

Testing on representatives of simple objects suffices even for a nonabelian
target. Only the source functor needs to preserve sums. This is useful for
actions taking values in categories of endofunctors.
-/

@[expose] public section
namespace CatLib.Semisimple

open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
    (ss : ∀ X : C, IsFiniteSemisimple X) (F G : C ⥤ D) [F.Additive]

include ss in
/-- Natural maps out of an additive functor are determined by their values on
simple representatives. No biproducts in the target are required. -/
theorem additive_natTrans_ext {f g : F ⟶ G}
    (h : ∀ i : SimpleClass C, f.app i.rep = g.app i.rep) : f = g := by
  ext X
  obtain ⟨n, v, ⟨e⟩⟩ := (ss X).exists_rep_decomposition
  let V (j : Fin n) := (v j).rep
  have sum : ∑ j, (e.hom ≫ biproduct.π V j) ≫ (biproduct.ι V j ≫ e.inv) = 𝟙 X := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]
  have sf := congrArg F.map sum
  rw [F.map_sum, F.map_id] at sf
  rw [← Category.id_comp (f.app X), ← Category.id_comp (g.app X), ← sf]
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.map_comp, Category.assoc, Category.assoc, f.naturality, g.naturality]
  erw [h (v j)]

variable (k : Type*) [Field k] [Linear k D]

include ss in
/-- Finite-dimensionality of `Nat(F,G)` from a finite split generating family
of simples. Neither linearity of the functors nor splitting of simple endomorphism
rings is needed. -/
theorem finite_natural_maps [Finite (SimpleClass C)]
    [∀ i : SimpleClass C, Module.Finite k (F.obj i.rep ⟶ G.obj i.rep)] :
    Module.Finite k (F ⟶ G) := by
  let r : (F ⟶ G) →ₗ[k] (∀ i : SimpleClass C, F.obj i.rep ⟶ G.obj i.rep) :=
    { toFun := fun a i => a.app i.rep
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective r fun _ _ e => additive_natTrans_ext ss F G (congrFun e)

end CatLib.Semisimple
