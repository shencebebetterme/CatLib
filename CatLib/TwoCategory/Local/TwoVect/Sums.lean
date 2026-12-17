/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:59:10 +08:00
-/
module

public import CatLib.TwoCategory.Local.Simple
public import CatLib.TwoCategory.Resolution

/-! # Direct sums of braided module categories

Suppose the projections and inclusions of a finite direct sum of module
categories intertwine the holonomies. Then a module functor is local iff
all its components are. This follows from the biproduct resolution in
the hom category and closure of locality under finite products. As the
local functors form full subcategories, both universal properties lift.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type t} [Category.{v} C] [MultifusionCategory k C] [BraidedCategory C]
  {ι : Type*} [Fintype ι] {D : ι → BraidedModCat.{v,u} k C}
  {M Z : BraidedModCat.{v,u} k C}
  (p : DirectSum (fun i => (D i).base) M.base)
  (hπ : ∀ i, preserves M (D i) (p.π i))
  (hι : ∀ i, preserves (D i) M (p.ι₀ i))

include hπ hι

/-- Test locality of a functor into a sum by composing with each projection. -/
theorem preserves_iff_project (f : Z.base ⟶ M.base) :
    preserves Z M f ↔ ∀ i, preserves Z (D i) (f ≫ p.π i) := by
  refine ⟨fun hf i => preserves_comp hf (hπ i), fun hf => ?_⟩
  exact (preserves Z M).prop_of_isLimit_fan (p.resolutionBilimit f).isLimit
    (fun i => preserves_comp (hf i) (hι i))

/-- Test locality of a functor out of a sum by restricting to each inclusion. -/
theorem preserves_iff_restrict (f : M.base ⟶ Z.base) :
    preserves M Z f ↔ ∀ i, preserves (D i) Z (p.ι₀ i ≫ f) := by
  refine ⟨fun hf i => preserves_comp (hι i) hf, fun hf => ?_⟩
  apply (preserves M Z).prop_of_iso (λ_ f)
  let F := postcomp M.base f
  have total := p.resolution_total (𝟙 M.base)
  let b := F.mapBicone (p.resolutionBicone (𝟙 M.base))
  let l : b.IsBilimit := isBilimitOfTotal _ (by
    dsimp only [b, Functor.mapBicone, DirectSum.resolutionBicone]
    simp_rw [← Functor.map_comp]
    rw [← Functor.map_sum, total, CategoryTheory.Functor.map_id])
  refine (preserves M Z).prop_of_isLimit_fan l.isLimit ?_
  intro i
  exact (preserves M Z).prop_of_iso (α_ (𝟙 M.base ≫ p.π i) (p.ι₀ i) f).symm
    (preserves_comp (preserves_comp (preserves_id M) (hπ i)) (hf i))

/-- The lifted projections exhibit a product in the local bicategory. -/
def liftProductCone : ProductCone D M where
  π i := ⟨p.π i, hπ i⟩
  universal Z := by
    refine {
      faithful := ⟨fun {f g α β} h => ?_⟩
      full := ⟨fun {f g} w => ?_⟩
      essSurj := ⟨fun f => ?_⟩ }
    · apply ObjectProperty.hom_ext
      apply p.toProductCone.hom_ext (f := f.obj) (g := g.obj)
      exact fun i => congrArg (fun t => t.hom) (congrFun h i)
    · obtain ⟨u, hu, _⟩ := p.toProductCone.existsUnique_cell (f := f.obj) (g := g.obj)
        (fun i => (w i).hom)
      exact ⟨ObjectProperty.homMk u, funext fun i => ObjectProperty.hom_ext _ (hu i)⟩
    · let g i := (f i).obj
      have hl : preserves Z M (p.toProductCone.lift g) :=
        (preserves_iff_project p hπ hι _).mpr fun i =>
          (preserves Z (D i)).prop_of_iso (p.toProductCone.liftπ g i).symm (f i).property
      exact ⟨⟨_, hl⟩, ⟨Pi.isoMk fun i => ObjectProperty.isoMk _ (p.toProductCone.liftπ g i)⟩⟩

/-- The lifted inclusions exhibit a coproduct in the local bicategory. -/
def liftCoproductCocone : CoproductCocone D M where
  ι₀ i := ⟨p.ι₀ i, hι i⟩
  couniversal Z := by
    refine {
      faithful := ⟨fun {f g α β} h => ?_⟩
      full := ⟨fun {f g} w => ?_⟩
      essSurj := ⟨fun f => ?_⟩ }
    · apply ObjectProperty.hom_ext
      apply p.toCoproductCocone.hom_ext (f := f.obj) (g := g.obj)
      exact fun i => congrArg (fun t => t.hom) (congrFun h i)
    · obtain ⟨u, hu, _⟩ := p.toCoproductCocone.existsUnique_cell (f := f.obj) (g := g.obj)
        (fun i => (w i).hom)
      exact ⟨ObjectProperty.homMk u, funext fun i => ObjectProperty.hom_ext _ (hu i)⟩
    · let g i := (f i).obj
      have hl : preserves M Z (p.toCoproductCocone.desc g) :=
        (preserves_iff_restrict p hπ hι _).mpr fun i =>
          (preserves (D i) Z).prop_of_iso (p.toCoproductCocone.ιDesc g i).symm (f i).property
      exact ⟨⟨_, hl⟩, ⟨Pi.isoMk fun i => ObjectProperty.isoMk _ (p.toCoproductCocone.ιDesc g i)⟩⟩

/-- Lift both universal properties and the orthogonality equations at once. -/
def liftDirectSum : DirectSum D M where
  toProductCone := liftProductCone p hπ hι
  toCoproductCocone := liftCoproductCocone p hπ hι
  diagonal i := ObjectProperty.isoMk _ (p.diagonal i)
  offDiagonal i j h := by
    rw [IsZero.iff_id_eq_zero]
    exact ObjectProperty.hom_ext _ ((p.offDiagonal i j h).eq_of_src _ _)

end CatLib.TwoCategory.TwoVect.BraidedModCat
