import CatLib.TQFT.ParallelTrace

/-! # Closing a cabled strand in an arbitrary additive context and a linked pair -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]

section Context

variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]
    [Preadditive D] [MonoidalPreadditive D] (r : RibbonStructure D)
    {F : C ⥤ D} [F.Additive]

example (X Y : C) (z : F.obj (X ⊗ Y) ⟶ F.obj (X ⊗ Y))
    (b : ∀ i : SimpleClass C,
      Module.Basis (Fin (fusionMultiplicity k X Y i.rep)) k (i.rep ⟶ X ⊗ Y)) :
    r.trace z = ∑ i : SimpleClass C, ∑ j,
      r.trace (F.map (b i j) ≫ z ≫ F.map (Semisimple.projectionOfBasis k i (b i) j)) :=
  r.trace_channels k (X ⊗ Y) (F := F) z b

example (X Y : C) (a : F ⟶ F) :
    r.trace (a.app (X ⊗ Y)) =
      ∑ i : SimpleClass C, fusionMultiplicity k X Y i.rep • r.trace (a.app i.rep) :=
  r.trace_parallel k X Y a

example (X Y : C) (a : F ⟶ F) (i : SimpleClass C) :
    r.trace (F.map ((simpleSupportProjector k (· = i)).app (X ⊗ Y)) ≫ a.app (X ⊗ Y)) =
      fusionMultiplicity k X Y i.rep • r.trace (a.app i.rep) :=
  r.trace_natural_isotypic k _ a i

end Context

section Cable

variable [BraidedCategory C] (r : RibbonStructure C) (X Y Z : C)

example :
    r.trace ((β_ (X ⊗ Y) Z).hom ≫ (β_ Z (X ⊗ Y)).hom) =
      ∑ i : SimpleClass C, fusionMultiplicity k X Y i.rep • r.positiveHopf i.rep Z :=
  r.positiveHopf_parallel k X Y Z

example (j : SimpleClass C) :
    (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
      (r.trace (r.θ.inv.app (X ⊗ Y) ▷ j.rep ≫
        (β_ (X ⊗ Y) j.rep).hom ≫ (β_ j.rep (X ⊗ Y)).hom)) =
      ∑ i : SimpleClass C, (fusionMultiplicity k X Y i.rep : k) *
        ((twistScalar k r i)⁻¹ * r.sMatrix k i j) := by
  simpa only [RibbonStructure.framedMeridian, RibbonStructure.framing_neg,
    RibbonStructure.framing_one, Iso.symm_hom, zpow_neg_one] using
    r.framedMeridian_parallel k X Y j (-1)

end Cable

open CatLib.RibbonStructure
#print axioms trace_sum
#print axioms trace_map_isotypic
#print axioms trace_sum_isotypic
#print axioms trace_channels
#print axioms trace_natural_isotypic
#print axioms trace_natural_sum
#print axioms trace_parallel
#print axioms framedUnknot_parallel
#print axioms positiveHopf_parallel
#print axioms framedMeridian_simple
#print axioms framedMeridian_parallel
