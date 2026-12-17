/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:04:28 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BalancedCentralSign
public import CatLib.TensorCategory.Semisimple.Grading
public import Mathlib.GroupTheory.Abelianization.Defs

/-! # The marked universal grading group

We use the presentation on the simple basis of the Grothendieck ring.
The mark is the degree of the negative lift of the unit. It is central
and has square one, even when its order drops in the abelianization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section
variable {D : Type*} [Category* D] [FusionCategory ℂ D]

/-- A tensor product isomorphism between simple representatives gives a
relation in the universal grading group. -/
theorem universalDegree_of_iso {i j k : SimpleClass D} (e : k.rep ≅ i.rep ⊗ j.rep) :
    (semisimpleUniversalGrading ℂ D).degree k =
      (semisimpleUniversalGrading ℂ D).degree i * (semisimpleUniversalGrading ℂ D).degree j := by
  apply (semisimpleUniversalGrading ℂ D).mul_degree
  apply (GrothendieckRing.composition_coeff_ne_zero_iff ℂ
    (IsMultifusionCategory.semisimple ℂ) i j k).mpr
  exact ⟨e.hom, fun h => id_nonzero k.rep (by rw [← e.hom_inv_id, h, Limits.zero_comp])⟩

theorem universalDegree_of_unit {i : SimpleClass D} (e : i.rep ≅ 𝟙_ D) :
    (semisimpleUniversalGrading ℂ D).degree i = 1 := by
  have h := universalDegree_of_iso (i := i) (j := i) (k := i)
    ((λ_ i.rep).symm ≪≫ whiskerRightIso e.symm i.rep)
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

end

namespace BalancedCover
open IntrinsicSphericalization
open scoped CatLib.BalancedCover.Cover
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The universal group of the sphericalization. -/
abbrev markedGroup := semisimpleUniversalGradingGroup ℂ (Cover C)

/-- The sign degree before abelianization. -/
def signDegree : markedGroup C :=
  (semisimpleUniversalGrading ℂ (Cover C)).degree (simpleClasses C (true, fusionUnitClass ℂ))

/-- The degree of a lift after abelianization. -/
def abDegree (i : SimpleClass (Cover C)) : Abelianization (markedGroup C) :=
  Abelianization.of ((semisimpleUniversalGrading ℂ (Cover C)).degree i)

/-- The class of the sign in the abelianization. -/
def signMark : Abelianization (markedGroup C) := Abelianization.of (signDegree C)

theorem degree_surjective :
    Function.Surjective (semisimpleUniversalGrading ℂ (Cover C)).degree :=
  semisimpleUniversalGrading_faithful ℂ (IsMultifusionCategory.semisimple ℂ)

theorem abDegree_surjective : Function.Surjective (abDegree C) :=
  Function.Surjective.comp (show Function.Surjective
    (Abelianization.of : markedGroup C →* _) from QuotientGroup.mk_surjective) (degree_surjective C)

instance markedGroup_finite : Finite (markedGroup C) := by
  let : Finite (SimpleClass (Cover C)) := Finite.of_equiv _ (simpleClasses C)
  exact Finite.of_surjective _ (degree_surjective C)

theorem abelianization_finite : Finite (Abelianization (markedGroup C)) := by
  let : Finite (SimpleClass (Cover C)) := Finite.of_equiv _ (simpleClasses C)
  exact Finite.of_surjective _ (abDegree_surjective C)

/-- The representative of the marked label is the negative lift of the unit. -/
def signRepIso : (simpleClasses C (true, fusionUnitClass ℂ)).rep ≅ signObject C :=
  signedObjectIso C true _ ≪≫ oppositeIso C (positiveLiftUnitIso C)

local notation "d" => semisimpleUniversalGrading ℂ (Cover C)
local notation "l" => simpleClasses C

/-- Tensoring with the sign on either side interchanges the two degrees. -/
theorem degree_opposite (b : Bool) (i : SimpleClass C) :
    (d).degree (l (!b, i)) = signDegree C * (d).degree (l (b, i)) ∧
    (d).degree (l (!b, i)) = (d).degree (l (b, i)) * signDegree C := by
  let A := signedObject C b i
  let e : (l (!b, i)).rep ≅ opposite C A :=
    signedObjectIso C (!b) i ≪≫ (oppositeSignedIso C b i).symm
  constructor
  · exact universalDegree_of_iso (i := l (true, fusionUnitClass ℂ)) (j := l (b,i))
      (e ≪≫ (signLeft C A).symm ≪≫ ((signRepIso C).symm ⊗ᵢ (signedObjectIso C b i).symm))
  · exact universalDegree_of_iso (i := l (b,i)) (j := l (true, fusionUnitClass ℂ))
      (e ≪≫ (signRight C A).symm ≪≫ ((signedObjectIso C b i).symm ⊗ᵢ (signRepIso C).symm))

theorem signDegree_commute (g : markedGroup C) : Commute (signDegree C) g := by
  obtain ⟨j, rfl⟩ := degree_surjective C g
  obtain ⟨⟨b,i⟩, rfl⟩ := (simpleClasses C).surjective j
  exact (degree_opposite C b i).1.symm.trans (degree_opposite C b i).2

theorem signDegree_sq : signDegree C ^ 2 = 1 := by
  rw [sq]
  exact (degree_opposite C true (fusionUnitClass ℂ)).1.symm.trans
    (universalDegree_of_unit (i := l (false, fusionUnitClass ℂ))
      (positiveRepIso C _ ≪≫ positiveLiftUnitIso C))

theorem signMark_sq : signMark C ^ 2 = 1 := by
  rw [signMark, ← map_pow, signDegree_sq, map_one]

end BalancedCover
end CatLib
