/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:04:25 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Subsingleton
public import CatLib.TensorCategory.Equivariantization.EtaleDescent
public import CatLib.FusionCategory.MaximalCondensation
public import CatLib.FusionCategory.EtaleTransport

/-! # Detecting anisotropy with the regular algebra

Condensation at the regular algebra recovers the original category. Its
maximality detects complete anisotropy, in which case it is also greatest
in the embedding order. The representation kernel then accounts for the
whole category of connected étale algebras, and conversely.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction Limits CondensableAlgebraClass
open scoped SubgroupAction FiniteGroupRepresentations Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Fintype G]
    [NeZero (Fintype.card G : k)] (H : Subgroup G) (C : Type*) [Category* C]
    [FusionCategory k C] [BraidedCategory C] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] [IsBraidedGroupAction G C]

/-- Class of the algebra of functions on a transitive group set. -/
def cosetClass : CondensableAlgebraClass k (EquivariantObject G C) :=
  of (cosetAlgebra_etale k H C)

omit [IsAlgClosed k] in
/-- Pullback along the projection from the group to the cosets. -/
theorem cosetClass_le_regular : cosetClass k H C ≤ cosetClass k (⊥ : Subgroup G) C := by
  let e := mapEmbedding (k := k) (repInclusion k G C) (repFullyFaithful k G C)
  exact e.monotone ((FiniteGroupRepresentations.cosetClass_le_iff k H ⊥).mpr ⟨1,bot_le⟩)

/-- A coset algebra is maximal exactly when the subgroup-equivariantization
has no further nontrivial connected étale algebras. -/
theorem cosetClass_isMax_iff :
    IsMax (cosetClass k H C) ↔ IsCompletelyAnisotropic k (EquivariantObject H C) := by
  let a := cosetAlgebra_etale k H C
  let := LocalModules.braidedFusion k (cosetAlgebra k H C).X a
  let := (LocalModules.braidedFusion k (cosetAlgebra k H C).X a).rigid
  exact (LocalModules.anisotropic_iff_maximal k _ a).symm.trans
    (cosetCondensation k H C).completelyAnisotropic_iff

variable (G)

/-- Condensing the regular algebra removes equivariance. -/
def regularCosetCondensation :
    LinearBraidedEquivalence k (LocalModules (cosetAlgebra k (⊥ : Subgroup G) C).X) C :=
  (cosetCondensation k (⊥ : Subgroup G) C).trans
    (trivialGroupEquivalence (⊥ : Subgroup G) C k)

/-- The original forgetful functor is monoidally isomorphic to taking
free local modules and then removing the regular algebra. -/
theorem freeRegularCosetCondensation :
    MonoidallyIsomorphic
      (LocalModules.freeOn (𝟭 _) (cosetAlgebra k (⊥ : Subgroup G) C).X
          (cosetAlgebra_transparent k (⊥ : Subgroup G) C) ⋙
        (regularCosetCondensation k G C).equiv.functor)
      (forget G C) :=
  freeLocalCosetForget k (⊥ : Subgroup G) C

theorem regular_isMax_iff : IsMax (cosetClass k (⊥ : Subgroup G) C) ↔
    IsCompletelyAnisotropic k C := by
  have : NeZero (Fintype.card (⊥ : Subgroup G) : k) := by
    rw [← Nat.card_eq_fintype_card, Subgroup.card_bot, Nat.cast_one]
    infer_instance
  exact (cosetClass_isMax_iff k (⊥ : Subgroup G) C).trans
    (trivialGroupEquivalence (⊥ : Subgroup G) C k).completelyAnisotropic_iff

private theorem regular_isTop_of_essImage (p : ∀ (A : EquivariantObject G C) [MonObj A],
    IsConnectedEtaleAlgebraObject k A → (repInclusion k G C).essImage A) :
    IsTop (cosetClass k (⊥ : Subgroup G) C) := by
  intro x
  let e := orderIsoOfEssImage (k := k) (repInclusion k G C) (repFullyFaithful k G C) p
  obtain ⟨y,rfl⟩ := e.surjective x
  obtain ⟨H,rfl⟩ := FiniteGroupRepresentations.cosetClass_surjective k y
  exact cosetClass_le_regular k H C

/-- Detection by the actual functor on connected étale algebras. -/
theorem etale_equivalence_iff :
    (CondensableAlgebraClass.mapFunctor (k := k) (repInclusion k G C) (repFullyFaithful k G C)).IsEquivalence ↔
      IsCompletelyAnisotropic k C := by
  rw [mapFunctor_isEquivalence_iff]
  exact ⟨fun p => (regular_isMax_iff k G C).mp
    (fun _ _ => regular_isTop_of_essImage k G C p _),
    fun h _ _ a => (exact_sequence k G C).1.essImage_of_etale h a.1⟩

/-- For the regular algebra of an equivariantization, maximality implies
that every connected étale algebra embeds in it. -/
theorem regular_isTop_iff : IsTop (cosetClass k (⊥ : Subgroup G) C) ↔
    IsCompletelyAnisotropic k C := by
  refine ⟨fun p => (regular_isMax_iff k G C).mp (fun _ _ => p _), fun h => ?_⟩
  exact regular_isTop_of_essImage k G C fun _ _ a =>
    (exact_sequence k G C).1.essImage_of_etale h a.1

/-- Equivariance preserves complete anisotropy exactly for a trivial acting
group, independently of faithfulness of the action. -/
theorem completelyAnisotropic_iff :
    IsCompletelyAnisotropic k (EquivariantObject G C) ↔
      Subsingleton G ∧ IsCompletelyAnisotropic k C := by
  constructor
  · intro h
    obtain ⟨e⟩ := h _ (cosetAlgebra_etale k (⊥ : Subgroup G) C)
    have dim : fusionFPDim k (cosetAlgebra k (⊥ : Subgroup G) C).X = 1 :=
      (fusionFPDim_iso k ((Mon.forget _).mapIso e.symm)).trans (fusionFPDim_unit k)
    rw [fpDim_cosetAlgebra, Subgroup.index_bot] at dim
    have : Subsingleton G :=
      (Nat.card_eq_one_iff_unique.mp (by exact_mod_cast dim : Nat.card G = 1)).1
    exact ⟨this,(trivialGroupEquivalence G C k).completelyAnisotropic_iff.mp h⟩
  · rintro ⟨h,a⟩
    exact (trivialGroupEquivalence G C k).completelyAnisotropic_iff.mpr a

end CatLib.EquivariantObject
