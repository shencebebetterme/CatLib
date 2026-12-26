/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:45:15 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.UnitaryModels
public import CatLib.FusionCategory.SuperWitt.RelativeProduct

/-! # Recover the unitary structure on the unconfined sector -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}

/-- Restrict the dagger and operator norm to a full fusion subcategory. -/
theorem unitary_subcategory {C : Type*} [Category* C] [UnitaryFusionCategory C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses ℂ C) :
    ∃ _c : CStarCategory S.Category, UnitaryMonoidalCategory S.Category := by
  let P := S.property
  let : DaggerCategory P.FullSubcategory := {
    dagger f := ObjectProperty.homMk (dagger f.hom)
    dagger_id X := ObjectProperty.hom_ext _ (DaggerCategory.dagger_id X.obj)
    dagger_comp f g := ObjectProperty.hom_ext _ (DaggerCategory.dagger_comp f.hom g.hom)
    dagger_dagger f := ObjectProperty.hom_ext _ (DaggerCategory.dagger_dagger f.hom) }
  let (X Y : P.FullSubcategory) : FiniteDimensional ℂ (X ⟶ Y) :=
    FiniteDimensional.of_injective (P.ι.mapLinearMap ℂ) P.ι.map_injective
  refine ⟨CStarCategory.ofFaithful P.ι (fun _ => rfl),?_⟩
  exact {
    tensor_dagger := fun f g => P.hom_ext (UnitaryMonoidalCategory.tensor_dagger f.hom g.hom)
    associator_unitary := fun A B C => P.hom_ext
      (UnitaryMonoidalCategory.associator_unitary A.obj B.obj C.obj)
    leftUnitor_unitary := fun A => P.hom_ext (UnitaryMonoidalCategory.leftUnitor_unitary A.obj)
    rightUnitor_unitary := fun A => P.hom_ext (UnitaryMonoidalCategory.rightUnitor_unitary A.obj) }

open SuperWitt in
/-- The entire centralizer in a unitary realization of an extension carries
the requisite unitary structure, even when the input sector is algebraic. -/
theorem Extends.unitary_base (h : Extends B X) (x : HasUnitary X) (p : IsPseudoUnitary X.C) :
    ∃ (D : SuperWitt.Model ℂ) (_c : CStarCategory D.C) (_u : UnitaryMonoidalCategory D.C),
      Nonempty (LinearBraidedEquivalence ℂ B.C D.C) ∧ UnitaryExtends D X := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨c,u⟩ := x
  let := UnitaryFusionCategory.ofExisting X.C
  let := SimpleClass.fintype ℂ X.C
  let j := B.base.toLinearBraidedEmbedding.trans i
  let D := Complement.model j X.nd
  let S := Complement.sub j
  let w : LinearBraidedEmbedding ℂ D.C X.C :=
    { F := S.property.ι, ff := S.property.fullyFaithfulι }
  have test (V : X.C) : S.property V ↔ i.F.essImage V := by
    rw [Complement.mem,(B.base.minimal_iff i).mp hi]
    exact ⟨fun h W => (h W).symm,fun h W => (h W).symm⟩
  obtain ⟨a,b⟩ := unitary_subcategory S
  let : CStarCategory D.C := a
  let : UnitaryMonoidalCategory D.C := b
  exact ⟨D,a,b,⟨i.equivToImage S.property test⟩,
    unitary_iff.mpr ⟨⟨w,(isMinimalExtension_iff w).mpr (Complement.fpDim j X.nd)⟩,⟨c,u⟩,p⟩⟩

end CatLib.Fermionic
