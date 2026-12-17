/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:17:25 +08:00
-/
module

public import CatLib.HopfAlgebra.CoendComparison
public import CatLib.CategoryTheory.Abelian.SubobjectEquivalence
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Lifting subobjects of the coend comparison (EGNO 1.10.1)

A subcomodule gives a subspace invariant under all natural endomorphisms
of the fiber functor. Once this subspace is realized as the range of a
morphism, its image in the source lifts the original subcomodule.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

universe u

/-- Two injective module maps with the same range exhibit isomorphic
subobjects, also inside any full subcategory of modules. -/
private theorem iso_of_range_eq {A : Type u} [Ring A] {P : ObjectProperty (ModuleCat.{u} A)}
    {X Y Z : P.FullSubcategory} (i : Y ⟶ X) (j : Z ⟶ X)
    (hi : Function.Injective i.hom.hom) (hj : Function.Injective j.hom.hom)
    (h : LinearMap.range j.hom.hom = LinearMap.range i.hom.hom) :
    ∃ t : Z ≅ Y, t.hom ≫ i = j := by
  let v := (LinearEquiv.ofInjective j.hom.hom hj).trans (LinearEquiv.ofEq _ _ h)
  let t := v.trans (LinearEquiv.ofInjective i.hom.hom hi).symm
  refine ⟨P.ι.preimageIso t.toModuleIso, ?_⟩
  apply P.ι.map_injective
  rw [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact LinearEquiv.ofInjective_symm_apply i.hom.hom (h := hi) (v z)

variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
    [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]

local notation "Q" => Coend F
local notation "E" => CategoryTheory.End F

/-- The range of a comodule map into a fiber is invariant under every
natural endomorphism of the fiber functor. -/
theorem comparison_range_stable {Y : FiniteRightComodule k Q} {X : C}
    (i : Y ⟶ (comparison F).obj X) (a : E) (x : F.obj X)
    (hx : x ∈ Set.range i.hom.hom) : (a.asHom.app X).hom x ∈ Set.range i.hom.hom := by
  obtain ⟨y, rfl⟩ := hx
  let l := WithConv.toConv (evaluate F a)
  exact ⟨l • y, (map_smul i.hom.hom l y).trans (contract_evaluate F a X _)⟩

/-- The subspace of a fiber underlying a subcomodule. -/
def comparisonRange {Y : FiniteRightComodule k Q} {X : C}
    (i : Y ⟶ (comparison F).obj X) : Submodule k (F.obj X) where
  carrier := Set.range i.hom.hom
  zero_mem' := ⟨0, map_zero i.hom.hom⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add i.hom.hom x y⟩
  smul_mem' t x hx := comparison_range_stable F i (.of (t • 𝟙 F)) x hx

variable [Abelian C] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)] in
/-- Passing to the image in the source leaves the range in the fiber unchanged. -/
theorem range_map_image_ι {Z X : C} (f : Z ⟶ X) :
    LinearMap.range (F.map (image.ι f)).hom = LinearMap.range (F.map f).hom := by
  have eq := F.map_comp (factorThruImage f) (image.ι f)
  rw [image.fac] at eq
  rw [eq, ModuleCat.hom_comp]
  exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    ((ModuleCat.epi_iff_surjective (F.map (factorThruImage f))).mp inferInstance))).symm

/-- To lift subobjects of the comparison, it suffices to realize the invariant
subspaces of the fibers as ranges. No faithfulness hypothesis is needed here. -/
theorem comparison_liftsSubobjects
    (lift : ∀ (X : C) (W : Submodule k (F.obj X)),
      (∀ (a : E) (x : F.obj X), x ∈ W → (a.asHom.app X).hom x ∈ W) →
      ∃ (Z : C) (f : Z ⟶ X), LinearMap.range (F.map f).hom = W) :
    LiftsSubobjects (comparison F) := by
  intro Y X i hi
  obtain ⟨Z, f, hf⟩ := lift X (comparisonRange F i) (comparison_range_stable F i)
  let g := image.ι f
  have inj : Function.Injective i.hom.hom := by
    let P := finiteRational (WithConv.linearEquiv k (Q →ₗ[k] k))
    exact (ModuleCat.mono_iff_injective (P.ι.map i)).mp inferInstance
  refine ⟨image f, g, iso_of_range_eq i ((comparison F).map g) inj ?_ ?_⟩
  · exact (ModuleCat.mono_iff_injective (F.map g)).mp inferInstance
  · ext x
    exact SetLike.ext_iff.mp ((range_map_image_ι F f).trans hf) x

end CatLib.MatrixCoefficient
