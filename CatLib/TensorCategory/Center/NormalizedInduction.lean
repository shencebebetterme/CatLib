/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 19:41:33 +08:00
-/
module

public import CatLib.TensorCategory.Center.PicardModuleAction

/-! # The tensor constraint in the induction description of the Picard boundary -/

@[expose] public section
noncomputable section
namespace CatLib.SectionTransport
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
open MonoidalOpposite Limits MonoidallyIsomorphic DualModuleCategory PositiveAction
universe u v
attribute [local instance] ActionEnd.exactLeft ActionEnd.additiveRight
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    [BraidedCategory C] (M : PicardModule k C)
local notation "N" => reverseBraided (A := C)
local notation "P" => Center.ofBraided C
local notation "O" => CenterOpposite.functor C
local notation "U" => Center.forget Cᴹᵒᵖ
local notation "R" => M.morita.dual.equiv.functor
local notation "I" => positiveInduction k C M.carrier
local notation "J" => centerAction C M.carrier k
local notation "DC" => DualModuleCategory C M.carrier k
local notation "V" => Center.forget (DC)
local notation "L" => (J) ⋙ V
local notation "B" => (O) ⋙ U ⋙ R
open BraidedAutEquivClass BraidedCategory
local notation "A" => (N) ⋙ (L)
local notation "D" => (N) ⋙ rightForget C
local notation "E" => M.morita.transport.equiv

/-- The functor is the identity on objects and maps. Its tensorator is
the double braiding. -/
theorem correction_μ (X Y : C) :
    μ (D) X Y = (doubleBraiding X Y).hom := by
  rw [comp_μ,rightForget_μ]
  change ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

theorem correction_iff :
    MonoidallyIsomorphic (𝟭 C) (D) ↔ Nonempty (BraidingTwist C) := by
  constructor
  · rintro ⟨i,h⟩
    let j : 𝟭 C ≅ 𝟭 C := i
    refine ⟨⟨j,fun X Y => ?_⟩⟩
    have r := h.tensor X Y
    rw [correction_μ] at r
    change 𝟙 _ ≫ j.hom.app (X ⊗ Y) = (j.hom.app X ⊗ₘ j.hom.app Y) ≫ _ at r
    rw [Category.id_comp] at r
    rw [r]
    simp [doubleBraiding]
  rintro ⟨t⟩
  let i : 𝟭 C ≅ (D) := t.θ
  refine ⟨i,isMonoidal_of_tensor i.hom fun X Y => ?_⟩
  rw [correction_μ]
  change 𝟙 _ ≫ t.θ.hom.app _ = (t.θ.hom.app X ⊗ₘ t.θ.hom.app Y) ≫ _
  rw [Category.id_comp,t.tensor]
  simp [doubleBraiding]

/-- Positive induction with the tensor structure carried by the right
action on the negative section. -/
abbrev normalized := (D) ⋙ I

theorem normalized_μ (X Y : C) (m : M.carrier) :
    ev M (μ (normalized M) X Y) m =
      (αₗ X Y m).inv ≫ (doubleBraiding X Y).hom ⊵ₗ m := by
  change ev M (μ (I) X Y) m ≫ (μ (D) X Y) ⊵ₗ m = _
  rw [ev_positive,correction_μ]

theorem normalized_iff :
    MonoidallyIsomorphic (I) (normalized M) ↔ Nonempty (BraidingTwist C) := by
  let := M.positiveTest
  have l : MonoidallyIsomorphic (𝟭 C ⋙ I) (I) :=
    ⟨(I).leftUnitor,inferInstanceAs (NatTrans.IsMonoidal (I).leftUnitor.hom)⟩
  rw [← correction_iff]
  exact ⟨fun h => MonoidallyIsomorphic.cancel (I) (l.trans h),
    fun h => l.symm.trans (h.whiskerRight (I))⟩


theorem boundary_comparison (S : LinearBraidedEquivalence k C C)
    (w : restrictionHom k C M.positiveSymmetry = of S) :
    MonoidallyIsomorphic (normalized M) (S.equiv.functor ⋙ A) := by
  have r := (restriction_eq_iff M.positiveSymmetry _).mp w
  change Restricts (N) (of M.morita.transport)⁻¹ (of S) at r
  rw [← of_symm] at r
  have p := (restricts_of_iff (N) M.morita.transport.symm S).mp r
  let := (E).inverseMonoidal
  let : S.equiv.functor.Monoidal := S.braided.toMonoidal
  have q := (p.whiskerRight (L)).trans (assoc S.equiv.functor (N) (L))
  exact (assoc (N) (rightForget C) (I)).trans <|
    ((right_factor M).whiskerLeft (N)).trans <|
    ((inverse_comparison M).symm.whiskerLeft (N)).trans <|
    (assoc (N) (E).inverse (L)).symm.trans q

/-- Equation (23) determines the braided class, including the tensor
constraint, over an arbitrary braided finite tensor category. -/
theorem boundary_iff (S : LinearBraidedEquivalence k C C) :
    MonoidallyIsomorphic (normalized M) (S.equiv.functor ⋙ A) ↔
      restrictionHom k C M.positiveSymmetry = of S := by
  refine ⟨fun h => ?_, boundary_comparison M S⟩
  let T := Quotient.out (restrictionHom k C M.positiveSymmetry)
  have w : restrictionHom k C M.positiveSymmetry = of T := (Quotient.out_eq _).symm
  let : Functor.IsEquivalence (A) := M.invertible
  exact w.trans (of_eq_iff.mpr (MonoidallyIsomorphic.cancel (A)
    ((boundary_comparison M T w).symm.trans h)))

theorem uncorrected_iff (S : LinearBraidedEquivalence k C C)
    (w : restrictionHom k C M.positiveSymmetry = of S) :
    MonoidallyIsomorphic (I) (S.equiv.functor ⋙ A) ↔ Nonempty (BraidingTwist C) := by
  rw [← normalized_iff M]
  have h := boundary_comparison M S w
  exact ⟨fun p => p.trans h.symm,fun p => p.trans h⟩


variable [IsAlgClosed k]

theorem crossed_boundary_iff (S : LinearBraidedEquivalence k C C) :
    MonoidallyIsomorphic (normalized M) (S.equiv.functor ⋙ A) ↔
      (PicardClasses.crossedModule k C).boundary (Quotient.mk _ M) = of S :=
  boundary_iff M S

omit [IsAlgClosed k] in
/-- Equation (36), with the module action given explicitly by restriction. -/
theorem twist_boundary (g : LinearBraidedEquivalence k C C) :
    restrictionHom k C (M.twist g).positiveSymmetry =
      of g * restrictionHom k C M.positiveSymmetry * (of g)⁻¹ := by
  rw [M.twist_symmetry,restriction_equivariant]

/-- Theorem 3.10, second identity, on representatives satisfying (23). -/
theorem twist_peiffer (S : LinearBraidedEquivalence k C C)
    (w : MonoidallyIsomorphic (normalized M) (S.equiv.functor ⋙ A))
    (T : PicardModule k C) :
    (Quotient.mk _ (T.twist S) : PicardClasses k C) =
      Quotient.mk _ M * Quotient.mk _ T * (Quotient.mk _ M : PicardClasses k C)⁻¹ := by
  rw [← T.twist_class,← (crossed_boundary_iff M S).mp w]
  exact (PicardClasses.crossedModule k C).peiffer _ _

end CatLib.SectionTransport
