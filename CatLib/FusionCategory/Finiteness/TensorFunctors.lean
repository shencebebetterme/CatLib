/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:15:27 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Tensorators
public import CatLib.FusionCategory.Finiteness.Functors

/-!
# Finiteness of tensor functors up to monoidal natural isomorphism

The multiplicity matrix determines the underlying functor up to isomorphism.
Transporting tensorators to a common underlying functor then reduces the
remaining choices to a finite quotient by `Aut(F)`. Both reductions choose
representatives inside the original family.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.31.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory DavydovYetter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D]
    {ι : Type*}

section Target
variable [MultifusionCategory k C]
variable [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
    [Linear k D] [MonoidalLinear k D] [∀ X Y : D, Module.Finite k (X ⟶ Y)]
    (T : ι → C ⥤ D) [∀ i, (T i).Additive] [∀ i, (T i).Monoidal] [∀ i, (T i).Linear k]

/-- The part of a family lying over one ordinary isomorphism class has a finite
cover by monoidal isomorphism classes. -/
theorem finite_tensorFunctors_over (j : ι) :
    ∃ s : Finset ι, ∀ i, Nonempty (T i ≅ T j) →
      ∃ b ∈ s, ∃ e : T i ≅ T b, e.hom.IsMonoidal := by
  classical
  let I := {i // Nonempty (T i ≅ T j)}
  let x (i : ι) : TensoratorSpace (T i) := ⟨_, inferInstance, rfl⟩
  let q (i : I) := Quotient.mk (TensoratorSpace.gaugeSetoid (T j))
    (TensoratorSpace.transport (x i.val) i.property.some)
  have := finite_tensorator_classes k (T j)
  let R := Set.range q
  let := Fintype.ofFinite R
  choose rep hr using fun r : R => r.property
  refine ⟨Finset.univ.image (fun r : R => (rep r).val), fun i h => ?_⟩
  let a : I := ⟨i, h⟩
  let r : R := ⟨q a, a, rfl⟩
  have eq : q a = q (rep r) := (hr r).symm
  obtain ⟨g, hg⟩ := Quotient.exact eq
  have ha := TensoratorSpace.compatible_transport (x i) a.property.some
  have hb := TensoratorSpace.compatible_transport (x (rep r).val) (rep r).property.some
  exact ⟨(rep r).val, Finset.mem_image_of_mem _ (Finset.mem_univ r), _,
    Compatible.isMonoidal ((ha.trans hg).trans hb.symm)⟩

/-- Lifting an ordinary finite cover to a monoidal one only requires that the
target have finite-dimensional morphism spaces and linear tensor product. -/
theorem finite_tensorFunctors_of_finite_underlying
    (h : ∃ s : Finset ι, ∀ i, ∃ j ∈ s, Nonempty (T i ≅ T j)) :
    ∃ s : Finset ι, ∀ i, ∃ j ∈ s, ∃ e : T i ≅ T j, e.hom.IsMonoidal := by
  classical
  obtain ⟨s, hs⟩ := h
  choose t ht using finite_tensorFunctors_over k T
  refine ⟨s.biUnion t, fun i => ?_⟩
  obtain ⟨j, hj, e⟩ := hs i
  obtain ⟨b, hb, f⟩ := ht j i e
  exact ⟨b, Finset.mem_biUnion.mpr ⟨j, hj, hb⟩, f⟩

end Target

variable [FusionCategory k C] [FusionCategory k D] (T : ι → C ⥤ D)
    [∀ i, (T i).Additive] [∀ i, (T i).Monoidal] [∀ i, (T i).Linear k]

/-- **Finiteness of tensor functors**. Between two fusion categories there are
only finitely many linear strong monoidal functors up to monoidal natural
isomorphism. This formulation applies to any subfamily. -/
theorem finite_tensorFunctors :
    ∃ s : Finset ι, ∀ i, ∃ j ∈ s, ∃ e : T i ≅ T j, e.hom.IsMonoidal :=
  finite_tensorFunctors_of_finite_underlying k T (finite_underlying_tensorFunctors k T)

/-- A family of pairwise monoidally nonisomorphic tensor functors is finite. -/
theorem finite_of_pairwise_tensorFunctors
    (h : ∀ i j, (e : T i ≅ T j) → e.hom.IsMonoidal → i = j) : Finite ι := by
  obtain ⟨s, hs⟩ := finite_tensorFunctors k T
  apply Finite.of_surjective (fun j : s => j.val)
  intro i
  obtain ⟨j, hj, e, he⟩ := hs i
  exact ⟨⟨j, hj⟩, (h i j e he).symm⟩

end CatLib
