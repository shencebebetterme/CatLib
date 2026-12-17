/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:23:53 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Boson
public import CatLib.FusionCategory.BosonAlgebra
public import CatLib.FusionCategory.Witt.ChargeObstruction

/-! # Local modules for the simple-current extension of `W(sp₆,4)`

The algebra on the sum of the unit and the full rectangle is connected
étale. Its category of local modules is nondegenerate, inherits a positive
ribbon structure and has no nontrivial invertible objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 140000

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (nd : IsMugerNondegenerate C) (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)

/-- Local modules as a Witt representative, retaining the base category as a parameter. -/
def localModel : Witt.Model ℂ := (Witt.ofCategory ℂ C nd).condense A h

theorem localModel_class : Witt.classOf (localModel nd A h) = Witt.classOf (Witt.ofCategory ℂ C nd) :=
  (Witt.condensation (Witt.ofCategory ℂ C nd) A h).symm

variable {r : RibbonStructure C} (hr : PositiveRibbon r)

def localRibbon : RibbonStructure (localModel nd A h).C :=
  LocalModules.ribbon ℂ A h r (hr.twist_eq_id h)

theorem localRibbon_positive : PositiveRibbon (localRibbon nd A h hr) :=
  LocalModules.positiveRibbon A h hr

theorem localModel_invertible (inv : letI := h.1.1
    ∀ X : LocalModules A, IsTensorInvertible X → Nonempty (X ≅ 𝟙_ (LocalModules A))) :
    ∀ X : (localModel nd A h).C, IsTensorInvertible X → Nonempty (X ≅ 𝟙_ (localModel nd A h).C) :=
  inv

end

theorem Model.nondegenerate {t : DynkinType} {k : ℕ} (m : Model t k) :
    IsMugerNondegenerate m.C :=
  (RibbonCategory.ribbon (C := m.C)).isModular_iff_isMugerNondegenerate.mp m.modular.modular

namespace SymplecticFour

/-- The order-two regular algebra in `W(sp₆,4)`. -/
abbrev T : S := (𝟙_ S) ⊞ J.rep

@[instance_reducible] def regular : MonObj T := BosonAlgebra.algebra J_square.some J_self

attribute [local instance] regular

theorem regular_etale : IsConnectedEtaleAlgebraObject ℂ T := by
  apply BosonAlgebra.connectedEtale J_square.some J_self
  rintro ⟨u⟩
  let : Simple (𝟙_ S) := FusionCategory.simpleUnit ℂ
  exact J_ne_unit (J.of_rep.symm.trans (SimpleClass.of_eq_iff.mpr ⟨u⟩))

theorem S_nondegenerate : IsMugerNondegenerate S :=
  (quantumModel (.C 3) 4).nondegenerate

/-- The Witt representative of the ambient symplectic category. -/
def ambient : Witt.Model ℂ := Witt.ofCategory ℂ S S_nondegenerate

/-- The condensed category `E`, with its braiding and nondegeneracy. -/
def E : Witt.Model ℂ := localModel S_nondegenerate T regular_etale

/-- Simple-current extension preserves the Witt class of the WZW model. -/
theorem witt_E : Witt.classOf E = Witt.classOf ambient :=
  localModel_class S_nondegenerate T regular_etale

/-- The local ribbon inherits its normalization from the WZW model. -/
def ribbon : RibbonStructure E.C := localRibbon S_nondegenerate T regular_etale S_positive

theorem E_positive : PositiveRibbon ribbon :=
  localRibbon_positive S_nondegenerate T regular_etale S_positive

theorem E_invertible : ∀ X : E.C, IsTensorInvertible X → Nonempty (X ≅ 𝟙_ E.C) :=
  localModel_invertible S_nondegenerate T regular_etale
    (local_invertible_unit T regular_etale (Iso.refl T))

/-- The inherited pivotal structure is the only one. -/
theorem E_unique : Subsingleton (PivotalStructure E.C) :=
  subsingleton_pivotal_of_trivial_invertibles ℂ E.nd E_invertible

end SymplecticFour
end CatLib.WZW
