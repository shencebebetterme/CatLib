/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 16:56:28 +08:00
-/
module

public import CatLib.HopfAlgebra.AntipodePeriod
public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonRecovery
public import CatLib.HopfAlgebra.QuantumDouble.TensorModel
import CatLib.HopfAlgebra.DrinfeldDoubleProperties.Theorems

/-! # Kauffman–Radford's criterion for ribbon structures on the double

R860 identifies the obstruction as a pair of compatible square roots
of the distinguished elements. We use the same modulus as in Radford's
fourth power formula, identify the three models of the double, and
recover the corresponding statement for their representation categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open HopfAlgebra WithConv
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Square roots of the distinguished group-like and character must
together induce the square of the antipode. -/
def HopfModulus.HasRibbonRoot {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (m : HopfModulus k H) : Prop :=
  ∃ (l : Hˣ) (β : H →ₐ[k] k), IsGroupLikeElem k (l : H) ∧ (l : H) * l = m.groupLike ∧
    toConv β.toLinearMap * toConv β.toLinearMap = toConv m.character.toLinearMap ∧
    ∀ x : H, antipode k (antipode k x) =
      l * HopfModulus.winding β x * (↑l⁻¹ : H)

namespace QuantumDouble
open QuasitriangularStructure
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (m : HopfModulus k H)

/-- The compatible roots give precisely the existence condition for
a ribbon element of the reconstructed double over an arbitrary field. -/
theorem ribbon_iff :
    Nonempty (quasitriangular k H).RibbonElement ↔ m.HasRibbonRoot := by
  obtain ⟨α, g, hα, _, hg, _, _, criterion⟩ := Hopf.DrinfeldDouble.exists_isRibbonElement_iff_proved k H
  have e : m = ⟨α, g, hα, hg⟩ := Subsingleton.elim _ _
  rw [e]
  let iso := (tensorModel_mapsR k H).ribbonEquiv.trans (tensorModelStructure k H).ribbonEquiv
  rw [iso.nonempty_congr, nonempty_subtype, tensorModelStructure_R]
  exact criterion

/-- Kauffman–Radford in the presentation by generators and relations. -/
theorem presented_ribbon_iff :
    Nonempty (presentedQuasitriangular k H).RibbonElement ↔ m.HasRibbonRoot :=
  (doubleEquiv_mapsR k H).ribbonEquiv.nonempty_congr.trans (ribbon_iff m)

/-- Existence of a compatible ribbon structure directly on representations. -/
theorem repRibbon_iff :
    Nonempty (quasitriangular k H).RepRibbon ↔ m.HasRibbonRoot :=
  (quasitriangular k H).ribbonElementEquiv.nonempty_congr.symm.trans (ribbon_iff m)

theorem presented_repRibbon_iff :
    Nonempty (presentedQuasitriangular k H).RepRibbon ↔ m.HasRibbonRoot :=
  (presentedQuasitriangular k H).ribbonElementEquiv.nonempty_congr.symm.trans
    (presented_ribbon_iff m)

end QuantumDouble
end CatLib
