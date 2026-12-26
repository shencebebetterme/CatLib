/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:01:58 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.RelativeProduct
public import CatLib.FusionCategory.Fermionic.UnitaryClasses

/-! # Relative products of unitary marked closures

One may perform the algebraic gluing and then take its unique unitary
class over the base. This retains both the inclusion and the unitary
comparison, without choosing a dagger on the Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic

namespace Zest.Marked
variable {B : SuperWitt.Model ℂ}

/-- Each zesting step glues in the class of Ising exponent two. -/
theorem forget_action_glue (n : ZMod 8) (x : Classes B) :
    forget (n +ᵥ x) = Extension.glue (forget x) (Extension.isingIndex.symm (even n)) := by
  rw [forget_action, Extension.glue, Extension.isingIndex.apply_symm_apply]

theorem relativeProduct_step (M : Marked B) (N : Extension (SuperWitt.sVec ℂ))
    (h : Extension.isingIndex N.cls = 2) :
    Fermionic.Extension.RelativeProduct M.toExtension N M.step.toExtension := by
  rw [← Extension.glue_eq_iff, Extension.glue, h]
  exact (forget_zest M.cls).symm

end Zest.Marked

namespace UnitaryClosure
open CategoryTheory FusionCenter
variable {B : SuperWitt.Model ℂ} [CStarCategory B.C] [UnitaryMonoidalCategory B.C]

/-- The relative product as a bijection onto the classes with actual
unitary structures, starting from any marked unitary closure. -/
def glueEquiv (x : Classes B) : Extension.Classes (SuperWitt.sVec ℂ) ≃ Classes B :=
  (Extension.glueEquiv (forget x)).trans (classesEquiv B).symm

@[simp] theorem forget_glueEquiv (x : Classes B) (g : Extension.Classes (SuperWitt.sVec ℂ)) :
    forget (glueEquiv x g) = Extension.glue (forget x) g :=
  (classesEquiv B).apply_symm_apply _

/-- On representatives the output is characterized by the two free
induction maps in the local module category. -/
theorem glueEquiv_eq_iff (M : UnitaryClosure B) (N : Extension (SuperWitt.sVec ℂ))
    (Z : UnitaryClosure B) :
    glueEquiv M.cls N.cls = Z.cls ↔ Fermionic.Extension.RelativeProduct M.toExtension N Z.toExtension := by
  rw [← (classesEquiv B).injective.eq_iff]
  change forget (glueEquiv M.cls N.cls) = forget Z.cls ↔ _
  rw [forget_glueEquiv, forget_cls, forget_cls, Extension.glue_eq_iff]

theorem exists_relativeProduct (M : UnitaryClosure B) (N : Extension (SuperWitt.sVec ℂ)) :
    ∃ Z : UnitaryClosure B, Fermionic.Extension.RelativeProduct M.toExtension N Z.toExtension ∧
      ∀ U : UnitaryClosure B, Fermionic.Extension.RelativeProduct M.toExtension N U.toExtension →
        Z.Equivalent U := by
  obtain ⟨Z, e⟩ := Quotient.exists_rep (glueEquiv M.cls N.cls)
  exact ⟨Z, (glueEquiv_eq_iff M N Z).mp e.symm,
    fun U h => cls_eq_iff.mp (e.trans ((glueEquiv_eq_iff M N U).mpr h))⟩

end UnitaryClosure
end CatLib.Fermionic
