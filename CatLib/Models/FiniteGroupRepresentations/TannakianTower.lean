/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:15:46 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StageComposition
public import CatLib.FusionCategory.FlattenFree
public import CatLib.Models.FiniteGroupRepresentations.TannakianEtale

/-! # Successive subgroup restriction in a Tannakian category

Fix a group realization and identify the first condensation with restriction
to a subgroup. Every further connected étale extension of the base algebra
then gives a subgroup of that subgroup, and the free functor for the larger
algebra realizes the two successive restrictions. The group and the first
comparison are fixed independently of the extension.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEquivalence
open CategoryTheory MonoidalCategory LocalModules FiniteGroupRepresentations
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
universe u
attribute [local instance] precomposeBraided subgroup_nonzero

variable {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]
    (E : LinearBraidedEquivalence k C (FDRep k G))
    {A : C} [MonObj A] [IsCommMonObj A] (ha : IsConnectedEtaleAlgebraObject k A)
    {K : Subgroup G} (R : LinearBraidedEquivalence k (LocalModules A) (FDRep k K))
    (r : freeOn (𝟭 C) A (E.model_transparent A) ⋙ R.equiv.functor ≅
      E.equiv.functor ⋙ restrict k K) [r.hom.IsMonoidal]

include ha r in
/-- A compatible group presentation for every second step, together with
the index formula for the relative algebra. -/
theorem subgroup_extension {B : C} [MonObj B] [IsCommMonObj B]
    (hb : IsConnectedEtaleAlgebraObject k B) (u : A ⟶ B) [IsMonHom u] :
    ∃ (H : Subgroup K) (T : LinearBraidedEquivalence k (LocalModules B) (FDRep k H)),
      fusionFPDim k B = fusionFPDim k A * H.index ∧
      ∃ e : freeOn (𝟭 C) B (E.model_transparent B) ⋙ T.equiv.functor ≅
        E.equiv.functor ⋙ restrict k K ⋙ restrict k H, e.hom.IsMonoidal := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let L := fromExtension u
  let := L.comm
  let h := fromExtension_connectedEtale k A u hb
  obtain ⟨H,eq⟩ := cosetClass_surjective k (R.condensableClasses (CondensableAlgebraClass.of h))
  have e := (R.subgroupClasses_eq_iff _ H).mpr eq.symm
  obtain ⟨S,b,mb⟩ := R.subgroup_restriction h H e
  obtain ⟨a,ma⟩ := freeInStages_transparent ha u (𝟭 C)
    (E.model_transparent A) (E.model_transparent B) (R.model_transparent L.X)
  refine ⟨H,(flattenExtension ha u).symm.trans S,?_,
    MonoidalQuotient.stageComposition a b r,MonoidalQuotient.stageComposition_monoidal a b r⟩
  exact (fpDim_carrier k A ha L.X).trans
    (congrArg (fusionFPDim k A * ·) (R.subgroup_index h H e))

end CatLib.LinearBraidedEquivalence

namespace CatLib
universe u
open CategoryTheory LocalModules FiniteGroupRepresentations
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
attribute [local instance] precomposeBraided subgroup_nonzero

/-- All free functors for connected étale extensions in a Tannakian
category are successive restrictions in a single finite group model.
The subgroup and the comparison at the first step are chosen before
the second algebra or its structure map. -/
theorem IsTannakian.restriction_tower {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
    (t : IsTannakian k C) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (E : LinearBraidedEquivalence k C (FDRep k G)),
      ∀ (A : C) [MonObj A] [IsCommMonObj A], IsConnectedEtaleAlgebraObject k A →
        ∃ (K : Subgroup G) (R : LinearBraidedEquivalence k (LocalModules A) (FDRep k K)),
          fusionFPDim k A = K.index ∧
          (∃ a : freeOn (𝟭 C) A (fun X => centralizes_of_symmetric X A) ⋙ R.equiv.functor ≅
            E.equiv.functor ⋙ restrict k K, a.hom.IsMonoidal) ∧
          ∀ (B : C) [MonObj B] [IsCommMonObj B], IsConnectedEtaleAlgebraObject k B →
            ∀ u : A ⟶ B, IsMonHom u →
            ∃ (H : Subgroup K) (S : LinearBraidedEquivalence k (LocalModules B) (FDRep k H)),
              fusionFPDim k B = fusionFPDim k A * H.index ∧
              ∃ b : freeOn (𝟭 C) B (fun X => centralizes_of_symmetric X B) ⋙ S.equiv.functor ≅
                E.equiv.functor ⋙ restrict k K ⋙ restrict k H, b.hom.IsMonoidal := by
  obtain ⟨G,g,fin,⟨E⟩⟩ := (isTannakian_iff_exists_fdRep k C).mp t
  let : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  refine ⟨G,g,fin,E,?_⟩
  intro A m c ha
  obtain ⟨K,eq⟩ := cosetClass_surjective k (E.condensableClasses (CondensableAlgebraClass.of ha))
  have h := (E.subgroupClasses_eq_iff _ K).mpr eq.symm
  obtain ⟨R,a,ma⟩ := E.subgroup_restriction ha K h
  refine ⟨K,R,E.subgroup_index ha K h,⟨a,ma⟩,?_⟩
  intro B n d hb u hu
  exact E.subgroup_extension ha R a hb u

end CatLib
