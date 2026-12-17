/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:35:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidSplitting
public import CatLib.FusionCategory.Frobenius.OrderedReduction
public import CatLib.FusionCategory.Frobenius.RigidIntegrality
public import CatLib.TensorCategory.Unitary.Modular
public import CatLib.CategoryTheory.Dagger.Norm
public import CatLib.RepresentationTheory.Unitary

/-! # Semisimplicity of braid multiplicities in unitary categories

For a simple source the composite with the adjoint is a scalar. Positivity
in the C*-category makes these scalars into an inner product. All Artin
generators preserve this product, so invariant subspaces split orthogonally.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Slots
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

section
variable {C : Type*} [Category* C] [UnitaryFusionCategory C] {S Y : C} [Simple S]

private def scalar (f : S ⟶ S) : ℂ := (endomorphism_simple_eq_smul_id ℂ f).choose

private theorem scalar_spec (f : S ⟶ S) : scalar f • 𝟙 S = f :=
  (endomorphism_simple_eq_smul_id ℂ f).choose_spec

private theorem positive (f : S ⟶ Y) : 0 ≤ (scalar (f ≫ dagger f)).re := by
  obtain ⟨g, hg⟩ := CStarCategory.comp_dagger_positive f
  have e : scalar (f ≫ dagger f) = (Complex.normSq (scalar g) : ℂ) := by
    apply smul_left_injective ℂ (id_nonzero S)
    dsimp only
    rw [scalar_spec, hg]
    conv_lhs => rw [← scalar_spec g]
    rw [CStarCategory.dagger_smul, DaggerCategory.dagger_id, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, smul_smul, Complex.star_def, Complex.mul_conj]
  rw [e, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- The dagger inner product on a multiplicity space, with the source simple. -/
@[instance_reducible] private def multiplicityInner (S Y : C) [Simple S] :
    InnerProductSpace.Core ℂ (S ⟶ Y) where
  inner f g := scalar (g ≫ dagger f)
  conj_inner_symm f g := by
    apply smul_left_injective ℂ (id_nonzero S)
    dsimp only
    rw [scalar_spec]
    simpa using congrArg dagger (scalar_spec (f ≫ dagger g))
  re_inner_nonneg := positive
  add_left f g h := by
    apply smul_left_injective ℂ (id_nonzero S)
    dsimp only
    rw [add_smul, scalar_spec, scalar_spec, scalar_spec, CStarCategory.dagger_add, Preadditive.comp_add]
  smul_left f g z := by
    apply smul_left_injective ℂ (id_nonzero S)
    dsimp only
    rw [scalar_spec, ← smul_smul, scalar_spec, CStarCategory.dagger_smul, Linear.comp_smul]
    rfl
  definite f h := by
    apply (CStarCategory.comp_dagger_eq_zero_iff f).mp
    rw [← scalar_spec (f ≫ dagger f), h, zero_smul]

end

variable {C : Type*} [Category.{0} C] [UnitaryBraidedFusionCategory C] (X V : C)

theorem crossing_unitary (n i : ℕ) : IsUnitaryIso (crossing X V n i) := by
  induction n generalizing i with
  | zero => simp [IsUnitaryIso, crossing]
  | succ n ih =>
    cases i with
    | succ i =>
      change dagger ((crossing X V n i).hom ▷ X) = (crossing X V n i).inv ▷ X
      rw [UnitaryMonoidalCategory.dagger_whiskerRight, ih i]
    | zero =>
      cases n with
      | zero => simp [IsUnitaryIso, crossing]
      | succ n =>
        have a := UnitaryMonoidalCategory.associator_unitary
          (InvolutiveCrossing.power (tensorRight X) V n) X X
        have b := UnitaryBraidedFusionCategory.braiding_unitary X X
        simp [IsUnitaryIso, crossing, lastCrossing, show dagger _ = _ from a,
          show dagger (α_ (InvolutiveCrossing.power (tensorRight X) V n) X X).inv =
            (α_ _ _ _).hom from a.symm, show dagger _ = _ from b]

theorem action_unitary {n : ℕ} (g : GroupOn n) :
    IsUnitaryIso (action X V n g).asIso := by
  have gen : g ∈ Subgroup.closure (Set.range (ArtinBraid.generator n)) := by
    rw [ArtinBraid.generator, PresentedGroup.closure_range_of]; trivial
  induction gen using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    rw [action_generator]
    exact crossing_unitary X V n i.val
  | one =>
    rw [map_one]
    exact DaggerCategory.dagger_id _
  | inv g _ h =>
    rw [map_inv]
    exact h.symm
  | mul g h _ _ a b =>
    rw [map_mul]
    change dagger ((action X V n h).asIso.hom ≫ (action X V n g).asIso.hom) = _
    rw [DaggerCategory.dagger_comp, a, b]
    rfl

variable (C) in
/-- All braid multiplicities are completely reducible, even if the image
is infinite. -/
theorem unitary_braid_splitting : BraidSplitting C := by
  intro X S _ n
  let B := multiplicityInner S (BraidPadding.word X n)
  let : NormedAddCommGroup (S ⟶ BraidPadding.word X n) := B.toNormedAddCommGroup
  let : InnerProductSpace ℂ (S ⟶ BraidPadding.word X n) := InnerProductSpace.ofCore B.toCore
  apply RepresentationTheory.unitaryRepresentation_semisimple
  intro g f h
  let e := (action X (𝟙_ C) n g).asIso
  change scalar ((h ≫ e.hom) ≫ dagger (f ≫ e.hom)) = scalar (h ≫ dagger f)
  have u : dagger e.hom = e.inv := action_unitary X _ g
  rw [DaggerCategory.dagger_comp, u, Category.assoc, e.hom_inv_id_assoc]

variable (C) in
/-- The unitary case of the pure braid hypothesis of Theorem 1.1. -/
theorem unitary_pure_splitting : PureSplitting C :=
  braid_iff_pure.mp (unitary_braid_splitting C)

end CatLib.Frobenius.Disk.Slots

namespace CatLib.Frobenius.Palcoux
open CategoryTheory External Sphere ColoredBraid

/-- Proposition 4.1 for a unitary braided category with a modular ribbon
structure. Only the two ordered comparisons and rigid integrality enter. -/
theorem proposition41_unitary {M : Type 1} [Category.{0} M] [UnitaryBraidedFusionCategory M]
    (r : RibbonStructure M) (hr : r.IsModular ℂ)
    (eg : EsnaultGroechenig) (sec : OrderedForms) (inj : OrderedBoundary) :
    SimpleSpectrum M := by
  let := SimpleClass.fintype ℂ M
  obtain ⟨van, ss⟩ := high_of_splitting M r hr (Disk.Slots.unitary_braid_splitting M) sec inj
  exact simple_iff.mpr (high_pure_iff.mp (high_characters M r (configuration eg) van ss))

end CatLib.Frobenius.Palcoux
