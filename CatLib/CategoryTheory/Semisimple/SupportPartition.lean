/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:31:59 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportComparison
public import CatLib.CategoryTheory.ProjectionBiproduct

/-! # Finite partitions of the simple support

A disjoint family of supports splits its union functorially as the
biproduct of the individual supported parts. Empty supports are allowed.
The indexing set can be in any universe.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Semisimple
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C I : Type*} [Category* C] [Abelian C]
    (ss : ∀ X : C, IsFiniteSemisimple X)
    {S T : Set (SimpleClass C)}

namespace Semisimple

theorem supportProjector_disjoint (h : Disjoint S T) (X : C) :
    (supportProjector S ss).app X ≫ (supportProjector T ss).app X = 0 := by
  apply map_ext_simple (𝟭 C) (ss X)
  intro i f
  change f ≫ (supportProjector S ss).app X ≫ _ = f ≫ 0
  rw [← Category.assoc, comp_supportProjector]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, comp_supportProjector ss T i f, ite_eq_right (Set.disjoint_left.mp h hi), comp_zero]
  · simp [hi]

end Semisimple

variable [Fintype I] (U : I → Set (SimpleClass C))
    (disj : Pairwise fun i j => Disjoint (U i) (U j))
    (cover : ∀ i, i ∈ T ↔ ∃ j, i ∈ U j)

include disj cover in
/-- A projector onto a finite disjoint union is the sum of its pieces. -/
theorem Semisimple.supportProjector_partition (X : C) :
    (supportProjector T ss).app X = ∑ j, (supportProjector (U j) ss).app X := by
  apply map_ext_simple (𝟭 C) (ss X)
  intro i f
  change f ≫ (supportProjector T ss).app X = f ≫ _
  rw [comp_supportProjector, Preadditive.comp_sum]
  by_cases hi : i ∈ T
  · obtain ⟨a,ha⟩ := (cover i).mp hi
    rw [ite_eq_left hi, Fintype.sum_eq_single a, comp_supportProjector, ite_eq_left ha]
    intro j ne
    rw [comp_supportProjector, ite_eq_right (Set.disjoint_left.mp (disj ne.symm) ha)]
  · rw [ite_eq_right hi]
    exact (Finset.sum_eq_zero (fun j _ => (comp_supportProjector ss (U j) i f).trans
      (ite_eq_right (fun hj => hi ((cover i).mpr ⟨j,hj⟩))))).symm

namespace SupportedPart
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A finite orthogonal family of split projections adding up to the
support projector realizes the supported part as a biproduct. No
disjointness of the simple supports of the summands is required. -/
def ofOrthogonal {X : C} (V : I → C) (a : ∀ i, V i ⟶ X) (b : ∀ i, X ⟶ V i)
    (split : ∀ i, a i ≫ b i = 𝟙 _)
    (off : ∀ i j, i ≠ j → (b i ≫ a i) ≫ b j ≫ a j = 0)
    (total : ∑ i, b i ≫ a i = (supportProjector T ss).app X) :
    SupportedPart (simpleSupport T) X :=
  ofSplitting ss T (biproduct.desc a) (biproduct.lift b)
    (biproduct_desc_lift_of_orthogonal a b split off)
    (by rw [biproduct.lift_desc,total])

/-- Take the actual biproduct of the parts belonging to the blocks.
The universal inclusion is the cotuple of their inclusions. -/
def partition {X : C} (p : ∀ i, SupportedPart (simpleSupport (U i)) X) :
    SupportedPart (simpleSupport T) X :=
  ofOrthogonal ss (fun i => (p i).obj) (fun i => (p i).ι) (fun i => (p i).retraction ss)
    (fun _ => ι_retraction ..) (fun i j ne => by
      rw [retraction_ι, retraction_ι]
      exact supportProjector_disjoint ss (disj ne) X)
    (by simp only [retraction_ι]; exact (supportProjector_partition ss U disj cover X).symm)

/-- Under a partition the projection functor acts blockwise on maps. -/
theorem partition_map (p : ∀ i X, SupportedPart (simpleSupport (U i)) X)
    {X Y : C} (f : X ⟶ Y) :
    (projection (fun Z => partition ss U disj cover (fun i => p i Z))).map f =
      biproduct.map (fun i => (projection (p i)).map f) := by
  apply (cancel_mono (partition ss U disj cover (fun i => p i Y)).ι).mp
  rw [projection_map_ι]
  change biproduct.desc (fun i => (p i X).ι) ≫ f =
    biproduct.map _ ≫ biproduct.desc (fun i => (p i Y).ι)
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.ι_desc_assoc, biproduct.ι_map_assoc, biproduct.ι_desc, projection_map_ι]

end SupportedPart
end CatLib
