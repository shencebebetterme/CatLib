/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:41:15 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Embedding
public import CatLib.TensorCategory.Deequivariantization.PointedRecovery

/-!
# Intrinsic recovery of an Izumi–Xu category

The order-two representation category of an Izumi equivariantization
is intrinsic as a central tensor subcategory. A tensor equivalence of
equivariantizations therefore already determines a tensor equivalence
before equivariantization.
-/

@[expose] public section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter CyclicTwo TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

/-- All nontrivial central invertible objects are isomorphic. -/
theorem central_uniqueness {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = table Model.izumiEquivariantization)
    (X Y : Center C) (i : IsTensorInvertible X) (j : IsTensorInvertible Y)
    (a : ¬ Nonempty (X ≅ 𝟙_ (Center C))) (b : ¬ Nonempty (Y ≅ 𝟙_ (Center C))) :
    Nonempty (X ≅ Y) := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit ℂ
  obtain ⟨z,⟨f⟩,⟨sq⟩,_⟩ := central_involution h
  have inv : IsTensorInvertible z.rep := ⟨_,⟨sq⟩,⟨sq⟩⟩
  have eq (Z : Center C) [Simple Z] (t : IsTensorInvertible Z)
      (nz : ¬ Nonempty (Z ≅ 𝟙_ (Center C))) : SimpleClass.of Z = z :=
    ((central_invertible_iff h inv f _).mp
      (t.of_iso (SimpleClass.repOfIso Z).symm)).resolve_left
        (fun p => nz (SimpleClass.of_eq_iff.mp p))
  let := i.simple
  let := j.simple
  exact SimpleClass.of_eq_iff.mp ((eq X i a).trans (eq Y j b).symm)

/-- Any tensor equivalence of the equivariantizations recovers a tensor
equivalence of their underlying categories. Only one fusion table must
be specified. -/
theorem recover_equivalence {D D' : Type*} [Category* D] [FusionCategory ℂ D]
    [Category* D'] [FusionCategory ℂ D'] [CategoricalGroupAction Two D]
    [TensorGroupAction ℂ Two D] [CategoricalGroupAction Two D'] [TensorGroupAction ℂ Two D']
    {e' : Fin 5 ≃ SimpleClass (EquivariantObject Two D')}
    (h' : categoryTable ℂ e' = table Model.izumiEquivariantization)
    (t : IsTensorEquivalent ℂ (EquivariantObject Two D) (EquivariantObject Two D')) :
    IsTensorEquivalent ℂ D D' :=
  EquivariantObject.tensor_equivalent_of_central_uniqueness (central_uniqueness h') t

end CatLib.RankFive.Izumi
