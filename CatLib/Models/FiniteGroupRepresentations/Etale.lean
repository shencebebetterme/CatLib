/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:57:11 +08:00
-/
module

public import CatLib.Classification.InvariantEquivalence
public import CatLib.GroupTheory.SubgroupOrbits
public import CatLib.Models.FiniteGroupRepresentations.EtaleSpectrum
public import CatLib.Models.FiniteGroupRepresentations.FunctionPullback

/-! # Connected étale algebras in ordinary finite group representations

Over an algebraically closed field whose characteristic does not divide the
group order, the algebra-embedding poset is the opposite of the subgroup
conjugacy poset. A subgroup gives the function algebra of its coset space.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory CondensableAlgebraClass
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {G : Type u} [Group G] [Finite G]
    [NeZero (Nat.card G : k)]

/-- The connected étale class attached to a subgroup. -/
def cosetClass (H : Subgroup G) : CondensableAlgebraClass k (FDRep k G) :=
  of (cosetAlgebra_etale k G H)

@[simp] theorem fpDim_cosetClass (H : Subgroup G) :
    fpDim (cosetClass k H) = H.index :=
  FiniteAction.fpDim k G (G ⧸ H)

omit [IsAlgClosed k] in
theorem cosetClass_le_iff (H K : Subgroup G) :
    cosetClass k H ≤ cosetClass k K ↔ ∃ g : ConjAct G, K ≤ g • H := by
  rw [cosetClass, cosetClass, of_le_of_iff, ← FiniteAction.map_between_cosets,
    (FiniteAction.pullbackEquiv k (G := G) (X := G ⧸ H) (Y := G ⧸ K)).nonempty_congr]
  exact ⟨fun ⟨f,hf⟩ => ⟨Mon.Hom.mk f⟩,fun ⟨F⟩ => ⟨F.hom,F.isMonHom_hom⟩⟩

theorem cosetClass_eq_iff (H K : Subgroup G) :
    cosetClass k H = cosetClass k K ↔ ∃ g : ConjAct G, g • K = H := by
  rw [← SubgroupOrbit.mk_eq_mk, le_antisymm_iff, le_antisymm_iff,
    cosetClass_le_iff, cosetClass_le_iff, SubgroupOrbit.mk_le_mk,
    SubgroupOrbit.mk_le_mk, and_comm]

theorem cosetClass_surjective : Function.Surjective (cosetClass k (G := G)) := by
  intro x
  induction x using Quotient.inductionOn with
  | h A =>
    have ha : IsConnectedEtaleAlgebraObject k A.obj.X := A.property
    obtain ⟨H,h⟩ := Spectrum.exists_cosetAlgebra A.obj.X ha
    exact ⟨H, ((of_eq_of_iff ha (cosetAlgebra_etale k G H)).mpr h).symm⟩

/-- A subgroup class determines a connected étale algebra class. -/
def fromSubgroup :
    (SubgroupConjugacyClass G)ᵒᵈ → CondensableAlgebraClass k (FDRep k G) :=
  fun x => Quotient.lift (s := MulAction.orbitRel (ConjAct G) (Subgroup G)) (cosetClass k)
    (fun H K h => (cosetClass_eq_iff k H K).mpr h) (OrderDual.ofDual x)

theorem fromSubgroup_le_iff (x y : (SubgroupConjugacyClass G)ᵒᵈ) :
    fromSubgroup k x ≤ fromSubgroup k y ↔ x ≤ y := by
  obtain ⟨H,h⟩ := SubgroupOrbit.mk_surjective (OrderDual.ofDual x)
  obtain ⟨K,j⟩ := SubgroupOrbit.mk_surjective (OrderDual.ofDual y)
  rw [← OrderDual.toDual_ofDual x, ← OrderDual.toDual_ofDual y, ← h, ← j]
  exact cosetClass_le_iff k H K

variable (G)

/-- Subgroup classification with the order of algebra embeddings. -/
def etaleClasses :
    CondensableAlgebraClass k (FDRep k G) ≃o (SubgroupConjugacyClass G)ᵒᵈ := by
  have bij : Function.Bijective (fromSubgroup k (G := G)) := by
    constructor
    · intro x y h
      exact le_antisymm ((fromSubgroup_le_iff k x y).mp h.le)
        ((fromSubgroup_le_iff k y x).mp h.ge)
    · intro y
      obtain ⟨H,rfl⟩ := cosetClass_surjective k y
      exact ⟨OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H),rfl⟩
  exact OrderIso.symm ⟨Equiv.ofBijective _ bij, fun {x y} => fromSubgroup_le_iff k x y⟩

@[simp] theorem etaleClasses_cosetClass (H : Subgroup G) :
    etaleClasses k G (cosetClass k H) = OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H) :=
  (etaleClasses k G).apply_symm_apply (OrderDual.toDual (SubgroupOrbit.mk (ConjAct G) H))

/-- Existence and recognition of the subgroup invariant on representatives. -/
theorem classifiedBy_subgroup :
    ClassifiedBy (isIsomorphicSetoid (condensableAlgebras k (FDRep k G)).FullSubcategory)
      (fun A => etaleClasses k G (ThinSkeleton.mk A)) (fun _ => True) :=
  ClassifiedBy.ofLabels (etaleClasses k G).toEquiv fun _ => rfl

theorem card_etale :
    Nat.card (CondensableAlgebraClass k (FDRep k G)) = Nat.card (SubgroupConjugacyClass G) :=
  Nat.card_congr (etaleClasses k G).toEquiv

end CatLib.FiniteGroupRepresentations
