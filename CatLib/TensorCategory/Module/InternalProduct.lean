/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:43:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.OrthogonalProduct
public import CatLib.TensorCategory.Module.Biproduct
public import CatLib.TensorCategory.Module.Components
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # External realization of an internal module direct sum

An internal direct sum over a finite type is equivalent, as a module
category, to the product of the component categories. The comparison
sums the underlying objects, with lineator induced by the adjunction
between summation and the diagonal.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsInternalModuleDirectSum
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {I M C : Type*} [Category* M] [Abelian M] [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] {S : I → ObjectProperty M} (d : IsInternalModuleDirectSum C S)

include d in
/-- The direct sum conditions are invariant under relabeling. -/
theorem reindex {J : Type*} (e : J ≃ I) : IsInternalModuleDirectSum C (fun j => S (e j)) where
  serre j := d.serre (e j)
  stable j := d.stable (e j)
  orthogonal {_ _} ne {_ _} x y f := d.orthogonal (e.injective.ne ne) x y f
  decompose X := by
    obtain ⟨n, V, hV, hX⟩ := d.decompose X
    refine ⟨n, V, fun a => ?_, hX⟩
    obtain ⟨i, hi⟩ := hV a
    obtain ⟨j, rfl⟩ := e.surjective i
    exact ⟨j, hi⟩

/-- Summation realizes the product of the components inside the ambient category. -/
def equivalence [Finite I] [LeftRigidCategory C] :
    letI := fun i => fullSubcategoryAction (S i) (d.stable i)
    ModuleEquivalence C (∀ i, (S i).FullSubcategory) M := by
  letI := fun i => fullSubcategoryAction (S i) (d.stable i)
  let F := ModuleFunctor.pi (fun i => fullSubcategoryModuleInclusion (S i) (d.stable i))
  refine { toModuleFunctor := F.comp (ModuleFunctor.biproduct C I M), isEquivalence := ?_ }
  change (ModuleDirectSum.assemble S).IsEquivalence
  have := ModuleDirectSum.assemble_full S d.orthogonal
  have := ModuleDirectSum.assemble_essSurj S d.serre d.decompose
  exact {}

end CatLib.IsInternalModuleDirectSum
