/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:10:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionSymmetry
public import CatLib.TensorCategory.Module.InductionBoundary
public import CatLib.TensorCategory.Module.DualCenterBraiding

/-! # From a module with invertible induction to a symmetry of the center -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory Category Functor.LaxMonoidal
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open BraidedAutEquivClass
open MonoidalLeftAction Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [FiniteTensorCategory k C]
    [BraidedCategory C] [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
local instance inductionPreservesColimits (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance inductionActionAdditive (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k
local notation "I" => positiveInduction k C M
local notation "N" => reverseBraided (A := C) ⋙ (J) ⋙ Center.forget (D)

omit [BraidedCategory C] [LinearModuleCategory C M k] in
theorem nonzero_of_faithful_functor (F : C ⥤ D) [F.Faithful] :
    ∃ m : M, ¬ IsZero m := by
  by_contra! h
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  apply id_nonzero (𝟙_ C)
  apply F.map_injective
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  exact (h _).eq_of_src _ _

omit [BraidedCategory C] in
theorem centerAction_reverses (X Y : Center C) :
    μ (J) X Y ≫ (J).map (β_ X Y).hom =
      (β_ ((J).obj Y) ((J).obj X)).inv ≫ μ (J) Y X := by
  let := reverseBraiding (Center (D))
  let := centerActionBraided k C M
  exact Functor.LaxBraided.braided (F := J) X Y

/-- The two tests of invertibility agree for a module over a finite tensor
category, with no assumption on the Müger center or a balancing twist. -/
theorem inductions_iff (C M : Type*) [Category* C] [FiniteTensorCategory k C]
    [BraidedCategory C] [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] :
    (positiveInduction k C M).IsEquivalence ↔
      (reverseBraided (A := C) ⋙ centerAction C M k ⋙
        Center.forget (DualModuleCategory C M k)).IsEquivalence := by
  by_cases nz : ∃ m : M, ¬ IsZero m
  · let := centerActionIsEquivalenceOfFaithful k (faithful_of_nonzero k (C := C) nz)
    exact induction_equivalence_iff (k := k) (centerAction C M k) (centerAction_reverses k)
  · constructor <;> intro a
    · exact (nz (nonzero_of_faithful_functor k (positiveInduction k C M))).elim
    · exact (nz (nonzero_of_faithful_functor k (reverseBraided (A := C) ⋙ centerAction C M k ⋙
        Center.forget (DualModuleCategory C M k)))).elim

local notation "K" => (reverseBraided (A := C) ⋙ J) ⋙ Center.forget (D)

/-- The normalized center equivalence is specified by a commuting square,
including the tensor constraints. -/
theorem exists_stabilizer (a : (N).IsEquivalence) :
    letI : Functor.IsEquivalence (K) := a
    ∃ H : LinearBraidedEquivalence k (Center C) (Center C),
      of H ∈ trivialOn k (Center.ofBraided C) ∧
      MonoidallyIsomorphic (H.equiv.functor ⋙ mapEquivalence (K)) (exchange C ⋙ J) := by
  let := centerActionIsEquivalenceOfFaithful k (faithful_of_nonzero k (C := C)
    (nonzero_of_faithful_functor k (N)))
  let : Functor.IsEquivalence (K) := a
  exact induction_symmetry (k := k) (J) (centerAction_reverses k)

/-- Only the negative induction test is needed. -/
def inductionStabilizer (a : (N).IsEquivalence) : trivialOn k (Center.ofBraided C) :=
  ⟨of (exists_stabilizer k a).choose,(exists_stabilizer k a).choose_spec.1⟩

theorem inductionStabilizer_eq_iff (a : (N).IsEquivalence)
    (F : LinearBraidedEquivalence k (Center C) (Center C)) :
    letI : Functor.IsEquivalence (K) := a
    of F = (inductionStabilizer k a).val ↔
      MonoidallyIsomorphic (F.equiv.functor ⋙ mapEquivalence (K)) (exchange C ⋙ J) := by
  let : Functor.IsEquivalence (K) := a
  let H := (exists_stabilizer k a).choose
  have w := (exists_stabilizer k a).choose_spec.2
  change of F = of H ↔ _
  rw [of_eq_iff]
  change MonoidallyIsomorphic F.equiv.functor H.equiv.functor ↔ _
  exact ⟨fun e => (e.whiskerRight _).trans w,fun t =>
    MonoidallyIsomorphic.cancel (mapEquivalence (K)) (t.trans w.symm)⟩

/-- For a balanced category, restriction of the module symmetry satisfies
the monoidal comparison (23) on the entire category. -/
theorem inductionStabilizer_boundary (a : (N).IsEquivalence) (t : BraidingTwist C)
    (S : LinearBraidedEquivalence k C C) :
    MonoidallyIsomorphic (I) (S.equiv.functor ⋙ N) ↔
      of S = restrictionHom k C (inductionStabilizer k a) := by
  let : Functor.IsEquivalence (K) := a
  have w := (exists_stabilizer k a).choose_spec
  exact induction_symmetry_boundary (J) t _ w.1 w.2 S

end CatLib.DualModuleCategory
