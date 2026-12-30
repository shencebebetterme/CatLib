/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:01:33 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Fermion
public import CatLib.FusionCategory.SuperWitt.TransparentSimples
public import CatLib.FusionCategory.Pointed.Isometry
import CatLib.FusionCategory.Pointed.TrivialFormFiber

/-! # Recognizing the category of super vector spaces by its odd line

An order-two object with negative self-crossing determines the quadratic
form on a pointed category of rank two. Thus one can compare two models
without choosing bases for their spaces of morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory PointedBraiding
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- The odd line has order two and negative crossing. -/
theorem Fermionic.oddLine : IsFermion (SVec.oddLine ℂ) := by
  refine ⟨?_, SVec.oddLine_crossing ℂ⟩
  let := FusionCategory.simpleUnit (C := SVec ℂ) ℂ
  let h := SVec.oddLine_invertible ℂ
  let := h.simple
  let := (h.tensor h).simple
  exact (SVec.simple_iso_unit_or_odd ℂ _).resolve_right
    (SVec.oddLine_tensor_not_iso ℂ (𝟭 (SVec ℂ)) (SVec.oddLine ℂ) (centralizes_of_symmetric _ _))

namespace IsFermion
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] {f : C}
    (h : IsFermion f)
    (cover : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f))

include h cover
theorem pointed : IsPointedTensorCategory (C := C) := by
  intro X s
  rcases cover X s with e | e
  · exact isTensorInvertible_unit.of_iso e.some.symm
  · exact h.invertible.of_iso e.some.symm

local notation "G" => Multiplicative (ZMod 2)
local notation "p" => Multiplicative.ofAdd (1 : ZMod 2)

/-- In parity coordinates the two self-crossings are exactly 1 and -1. -/
theorem parityFormOnOdd :
    letI := PointedFusionCategory.ofExisting ℂ C (h.pointed cover)
    letI := finiteUnits ℂ C
    ∃ u : G ≃* (Skeleton C)ˣ, Nonempty (f ≅ rep (u p)) ∧
      ∀ a, (fusionForm ℂ C).q (u a) =
      if a = 1 then 1 else -1 := by
  let := PointedFusionCategory.ofExisting ℂ C (h.pointed cover)
  let := finiteUnits ℂ C
  let := FusionCategory.simpleUnit (C := C) ℂ
  let d := ((isTensorInvertible_iff_isUnit f).mp h.invertible).unit
  have sq : d * d = 1 := by
    apply Units.ext
    change toSkeleton f * toSkeleton f = toSkeleton (𝟙_ C)
    rw [← Skeleton.toSkeleton_tensorObj]
    exact toSkeleton_eq_toSkeleton_iff.mpr h.square
  have ne : d ≠ 1 := fun e => h.ne_unit
    (toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val e))
  have pair : ∀ a : G, a = 1 ∨ a = p := by decide
  have pp : p * p = 1 := by decide
  have pn : p ≠ 1 := by decide
  let u : G →* (Skeleton C)ˣ := MonoidHom.mk' (fun a => if a = 1 then 1 else d) (by
    intro a b
    rcases pair a with rfl|rfl <;> rcases pair b with rfl|rfl <;> simp [pp,pn,sq])
  have uq : u p = d := by change (if p = 1 then 1 else d) = d; exact ite_eq_right pn
  have bij : Function.Bijective u := by
    constructor
    · intro a b
      rcases pair a with rfl|rfl <;> rcases pair b with rfl|rfl <;> simp [uq,ne,ne.symm]
    · intro g
      rcases cover (rep g) (PointedBraiding.invertible g).simple with a | a
      · refine ⟨1, (map_one u).trans ?_⟩
        exact (Units.ext ((toSkeleton_fromSkeleton_obj g.val).symm.trans
          (toSkeleton_eq_toSkeleton_iff.mpr a))).symm
      · refine ⟨p, uq.trans ?_⟩
        exact (Units.ext ((toSkeleton_fromSkeleton_obj g.val).symm.trans
          (toSkeleton_eq_toSkeleton_iff.mpr a))).symm
  refine ⟨MulEquiv.ofBijective u bij, ?_, fun a => ?_⟩
  · change Nonempty (f ≅ rep (u p))
    rw [uq]
    exact ⟨(fromSkeletonToSkeletonIso _).symm⟩
  change (fusionForm ℂ C).q (u a) = _
  rcases pair a with rfl|rfl
  · rw [map_one, PreMetricForm.q_one, ite_eq_left rfl]
  rw [uq, ite_eq_right pn]
  let := (h.invertible.tensor h.invertible).simple
  have e : f ≅ rep d := (fromSkeletonToSkeletonIso _).symm
  apply Units.ext
  exact smul_left_injective ℂ (id_nonzero (f ⊗ f))
    ((self_spec_of_iso (hasScalarEnd_unit ℂ (C := C)) e).symm.trans
      (by simpa using h.crossing))

/-- The parity form after forgetting the chosen odd object. -/
theorem parityForm :
    letI := PointedFusionCategory.ofExisting ℂ C (h.pointed cover)
    letI := finiteUnits ℂ C
    ∃ u : G ≃* (Skeleton C)ˣ, ∀ a, (fusionForm ℂ C).q (u a) =
      if a = 1 then 1 else -1 := by
  obtain ⟨u,_,hu⟩ := h.parityFormOnOdd cover
  exact ⟨u,hu⟩

end IsFermion

/-- Recognition by simple objects and the self-crossing of the nontrivial one. -/
theorem IsFermion.sVecEquivalenceOnOdd {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {f : C} (h : IsFermion f)
    (cover : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f)) :
    ∃ E : LinearBraidedEquivalence ℂ (SVec ℂ) C,
      Nonempty (E.equiv.functor.obj (SVec.oddLine ℂ) ≅ f) := by
  have hc := fun (X : SVec ℂ) (_ : Simple X) => SVec.simple_iso_unit_or_odd ℂ X
  let := PointedFusionCategory.ofExisting ℂ (SVec ℂ) (Fermionic.oddLine.pointed hc)
  let := PointedFusionCategory.ofExisting ℂ C (h.pointed cover)
  let := finiteUnits ℂ (SVec ℂ)
  let := finiteUnits ℂ C
  obtain ⟨e,⟨i⟩,t⟩ := Fermionic.oddLine.parityFormOnOdd hc
  obtain ⟨u,⟨j⟩,s⟩ := h.parityFormOnOdd cover
  obtain ⟨E,m⟩ := (exists_equivalence_on_units_iff (e.symm.trans u)).mpr (fun a => by
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [t, MulEquiv.trans_apply, e.symm_apply_apply, s])
  have v := m (e (Multiplicative.ofAdd (1 : ZMod 2)))
  rw [MulEquiv.trans_apply, e.symm_apply_apply] at v
  exact ⟨E,⟨E.equiv.functor.mapIso i ≪≫ v.some ≪≫ j.symm⟩⟩

/-- Recognition as super vector spaces, in any hom universe. -/
theorem IsFermion.sVecEquivalence {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    {f : C} (h : IsFermion f)
    (cover : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f)) :
    Nonempty (LinearBraidedEquivalence ℂ (SVec ℂ) C) :=
  (h.sVecEquivalenceOnOdd cover).nonempty

end CatLib
