/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:02:58 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Functors
public import CatLib.TwoCategory.StateSum.Unitary.Pentagon
public import CatLib.TwoCategory.Pointed.Pentagon.Change

/-! # The dagger bicategory of phase-labelled vertices

Reflection sends a phase to its complex conjugate. Each actual
pentagonator, gauge comparison, and change of tensorator becomes a
unitary isomorphism of unitary transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace Unitary
open Pointed Pointed.Pentagon
open scoped Pseudofunctor.StrongTrans ComplexConjugate
set_option backward.isDefEq.respectTransparency false
variable {G H : Type*}

def value {X Y : Vertex G Circle} {f g : X ⟶ Y} (u : f ⟶ g) : Circle := u

/-- Reflect a 2-cell by inverting its phase. -/
instance phaseDagger (X Y : Vertex G Circle) : DaggerCategory (X ⟶ Y) where
  dagger u := @Inv.inv Circle _ (value u)
  dagger_id _ := (inv_one : (1 : Circle)⁻¹ = 1)
  dagger_comp u v := mul_inv_rev (value u) (value v)
  dagger_dagger u := inv_inv (value u)

instance arrowDagger (X Y : Vertex G Circle) : DaggerCategory (Pointed.Pentagon.Arrow X Y) :=
  phaseDagger X Y

theorem phase_conjugate {X Y : Vertex G Circle} {f g : X ⟶ Y} (u : f ⟶ g) :
    (value (dagger u) : ℂ) = conj (value u : ℂ) := Circle.coe_inv_eq_conj _

theorem phase_unitary {X Y : Vertex G Circle} {f g : X ⟶ Y} (e : f ≅ g) :
    IsUnitaryIso e := by
  change (value e.hom)⁻¹ = (value e.inv)
  apply mul_left_cancel (a := (value e.hom))
  rw [mul_inv_cancel]
  exact e.hom_inv_id.symm

instance phaseBicategory (G : Type*) : DaggerBicategory (Vertex G Circle) where
  left _ _ _ _ := rfl
  right _ _ := rfl
  assoc _ _ _ := phase_unitary _
  unitLeft _ := phase_unitary _
  unitRight _ := phase_unitary _

theorem phase_tensor (G : Type*) [Monoid G] : DaggerPseudofunctor (tensor G Circle) where
  map u := (mul_inv (value u.1) (value u.2)).symm
  unit _ := phase_unitary _
  compIso _ _ := phase_unitary _

theorem phase_relabel (i : G → H) : DaggerPseudofunctor (relabel Circle i) where
  map _ := rfl
  unit _ := phase_unitary _
  compIso _ _ := phase_unitary _

section Modifications
variable {B : Type*} [Bicategory B] {F K : B ⥤ᵖ Vertex G Circle}

/-- Every transformation with values in phase vertices has unitary naturality. -/
def unitaryTrans (η : F ⟶ K) : UnitaryTransformation F K :=
  ⟨η,fun _ _ _ => phase_unitary _⟩

/-- View the same modification in the dagger category of unitary transformations. -/
def unitaryModification {η θ : F ⟶ K} (e : η ≅ θ) : unitaryTrans η ≅ unitaryTrans θ :=
  (unitaryNaturality F K).isoMk e

theorem modification_unitary {η θ : F ⟶ K} (e : η ≅ θ) :
    IsUnitaryIso (unitaryModification e) := by
  apply ObjectProperty.hom_ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro X
  change (value (e.hom.as.app X))⁻¹ = value (e.inv.as.app X)
  apply mul_left_cancel (a := (value (e.hom.as.app X)))
  rw [mul_inv_cancel]
  exact (congrArg (fun t : η ⟶ η => t.as.app X) e.hom_inv_id).symm

end Modifications

variable [Group G] [Group H]

/-- The pentagonator is unitary as an isomorphism of transformations. -/
theorem pentagon_unitary (M : Model G Circle) :
    IsUnitaryIso (unitaryModification M.pentagon) := modification_unitary _

theorem comparison_unitary {M : Model G Circle} {N : Model H Circle} {i : G →* H}
    (F : Gauge M N i) : IsUnitaryIso (unitaryModification F.iso) := modification_unitary _

theorem change_unitary {M : Model G Circle} {N : Model H Circle} {i : G →* H}
    {F K : Gauge M N i} (t : Change F K) :
    IsUnitaryIso (unitaryModification t.iso) := modification_unitary _

/-- The opposite orientation reads off the conjugate scalar of the given
component in the inverse pentagon modification. -/
theorem inverse_face (M : Model G Circle) (a b c d : G) :
    (value (M.pentagon.inv.as.app (((⟨a⟩,⟨b⟩),⟨c⟩),⟨d⟩)) : ℂ) =
      conj (M.scalar a b c d : ℂ) := by
  have h := congrArg (fun m => (m : unitaryTrans (long G Circle) ⟶
    unitaryTrans (short G Circle)).hom.as.app (((⟨a⟩,⟨b⟩),⟨c⟩),⟨d⟩)) (pentagon_unitary M)
  exact (congrArg ((↑) : Circle → ℂ) h).symm.trans (Circle.coe_inv_eq_conj _)

/-- The two pastings of the five-object coherence diagram cancel after
reflection of one half. -/
theorem reflected_coherence (M : Model G Circle) (a b c d e : G) :
    positive M.pentagon a b c d e ≫ dagger (negative M.pentagon a b c d e) =
      𝟙 (route Circle a b c d e) := by
  rw [M.coherent a b c d e]
  exact mul_inv_cancel (value (negative M.pentagon a b c d e))

end Unitary
end CatLib.TwoCategory
