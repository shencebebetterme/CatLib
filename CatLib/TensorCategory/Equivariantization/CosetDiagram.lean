/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:28:47 +08:00
-/
module

public import CatLib.FusionCategory.AugmentedDiagram
public import CatLib.TensorCategory.Equivariantization.RelativeCoset

/-! # Naturality of the identification of coset fibers

Let a diagram of subgroups of the acting group lie below a fixed
subgroup. Condensing the fixed base identifies the corresponding relative
algebras with the diagram of functions on the fibers. The identification
respects every inclusion in the diagram and all composites.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction
open scoped SubgroupAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

universe u
variable (k : Type u) [Field k] {G : Type u} [Group G] {I : Type*} [Category* I]
    (H : I → Subgroup G) (h : ∀ {i j : I}, (i ⟶ j) → H j ≤ H i)
    (C : Type*) [Category* C]

section Carrier

variable [Finite G] [TensorCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]

/-- A diagram of homogeneous spaces acts contravariantly on function algebras. -/
def cosetDiagram : I ⥤ Mon (EquivariantObject G C) where
  obj i := cosetAlgebra k (H i) C
  map p := cosetExtension k (h p) C
  map_id i := cosetExtension_id k C (H i)
  map_comp p q := (cosetExtension_comp k (h q) C (h p)).symm

variable {K : Subgroup G} (u : ∀ i, H i ≤ K)

/-- Pullbacks from the common base define a compatible family of extensions. -/
def cosetBase :
    (Functor.const I).obj (cosetAlgebra k K C) ⟶ cosetDiagram k H h C where
  app i := cosetExtension k (u i) C
  naturality i _ p := (Category.id_comp _).trans (cosetExtension_comp k (h p) C (u i)).symm

/-- Diagram of functions on the fibers over the identity coset. -/
abbrev cosetFiberDiagram (K : Subgroup G) : I ⥤ Mon (EquivariantObject K C) :=
  cosetDiagram k (fun i => (H i).subgroupOf K) (fun p => Subgroup.subgroupOf_mono K (h p)) C

/-- Intersecting every subgroup with a fixed subgroup defines a natural
fiber map, even when the diagram does not lie below that subgroup. -/
def cosetFibers (K : Subgroup G) :
    cosetDiagram k H h C ⋙ (restrict K C).mapMon ⟶ cosetFiberDiagram k H h C K where
  app i := cosetFiberMap k C (H i) K
  naturality _ _ p := Mon.Hom.ext (cosetFiberMap_naturality k (h p) C K)

instance cosetDiagram_comm [BraidedCategory C] [IsBraidedGroupAction G C] (i : I) :
    IsCommMonObj ((cosetDiagram k H h C).obj i).X :=
  cosetAlgebra_comm k (H i) C

end Carrier

variable [IsAlgClosed k] [Fintype G] [NeZero (Fintype.card G : k)] [FusionCategory k C]
    [BraidedCategory C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [IsBraidedGroupAction G C] {K : Subgroup G} (u : ∀ i, H i ≤ K)

local notation "E" => cosetCondensation k K C
local notation "B" => cosetDiagram k H h C
local notation "a" => cosetBase k H h C u

/-- A single natural isomorphism identifies all the relative algebras
simultaneously with their fibers. -/
def cosetRelativeNatIso :
    LocalModules.relativeDiagram (A := (cosetAlgebra k K C).X) (B) (a) ⋙ (E).equiv.functor.mapMon ≅
      cosetFiberDiagram k H h C K :=
  LocalModules.relativeDiagramIso (A := (cosetAlgebra k K C).X) (Z := cosetFiberDiagram k H h C K)
    (restrict K C) (cosetAlgebra_transparent k K C)
    (cosetAlgebra_etale k K C) (dominant_restrict K C) (cosetCharacter k K C)
    (coset_dimension k K C) (B) (a) (cosetFibers k H h C K)
    (fun i => cosetExtension_fiber k (u i) C)
    (fun i => cosetAlgebra_etale k (H i) C)
    (fun i => cosetAlgebra_etale k ((H i).subgroupOf K) C)
    (fun i => coset_relative_dimension k (u i) C)

@[simp] theorem cosetRelativeNatIso_app (i : I) :
    (cosetRelativeNatIso k H h C u).app i = cosetRelativeIso k (u i) C := rfl

/-- Compatibility with the quotient characterizes the complete family. -/
theorem cosetRelativeNatIso_unique
    (e : LocalModules.relativeDiagram (A := (cosetAlgebra k K C).X) (B) (a) ⋙ (E).equiv.functor.mapMon ≅
      cosetFiberDiagram k H h C K) :
    e = cosetRelativeNatIso k H h C u ↔ ∀ i,
      (cosetQuotient k C K).app (LocalModules.fromExtension (cosetExtension k (u i) C).hom).X ≫
        (e.hom.app i).hom = (cosetFiberMap k C (H i) K).hom :=
  LocalModules.relativeDiagramIso_unique (A := (cosetAlgebra k K C).X)
    (Z := cosetFiberDiagram k H h C K) (restrict K C) (cosetAlgebra_transparent k K C)
    (cosetAlgebra_etale k K C) (dominant_restrict K C) (cosetCharacter k K C)
    (coset_dimension k K C) (B) (a) (cosetFibers k H h C K)
    (fun i => cosetExtension_fiber k (u i) C)
    (fun i => cosetAlgebra_etale k (H i) C)
    (fun i => cosetAlgebra_etale k ((H i).subgroupOf K) C)
    (fun i => coset_relative_dimension k (u i) C) e

end CatLib.EquivariantObject
