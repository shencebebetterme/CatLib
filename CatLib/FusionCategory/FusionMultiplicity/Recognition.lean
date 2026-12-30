/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:56:26 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorReconstruction
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Resize
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Realizing a numbered fusion system by an equivalent rigid recoupling -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]

/-- No restriction on the universe of either objects or morphisms. -/
theorem exists_equivalent_of_multiplicities (e : I ≃ SimpleClass C)
    (hmul : ∀ a b c : I, fusionMultiplicity k (e a).rep (e b).rep (e c).rep =
      Fintype.card {i : M // N.allows a b c i}) :
    ∃ A : N.Recoupling k, Nonempty (RigidCategory A.Space) ∧ IsTensorEquivalent k A.Space C := by
  obtain ⟨D,cat,fus,E,l,⟨m⟩⟩ := FusionCategory.exists_standard_model k C
  let := E.functor.additive_of_preserves_binary_products
  obtain ⟨A,F,L,⟨M'⟩,_⟩ := N.exists_recoupling_of_multiplicities k
    (e.trans (SimpleClass.equivOfEquivalence E)) (split_of_isAlgClosed D k) (by
      intro a b c
      let q := SimpleClass.mapRepIso E.functor
      exact (fusionMultiplicity_congr k (q (e a)) (q (e b)) (q (e c))).trans
        ((fusionMultiplicity_map k E.functor _ _ _).trans (hmul a b c)))
  refine ⟨A,⟨rigidCategoryOfEquivalence F.toAdjunction⟩,?_⟩
  have f : IsTensorEquivalent k A.Space D := (isTensorEquivalent_iff ..).mpr
    ⟨F,M',F.functor.additive_of_preserves_binary_products,L⟩
  have g : IsTensorEquivalent k C D := (isTensorEquivalent_iff ..).mpr ⟨E,m,inferInstance,l⟩
  exact f.trans g.symm

end CatLib.FusionMultiplicity.Rules
