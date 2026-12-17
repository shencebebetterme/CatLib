/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:54:59 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Ribbon
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistIsomorphism
public import CatLib.TensorCategory.Ribbon.RibbonStructures

/-! # Recovering a ribbon element from the twist on finite-dimensional representations -/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

namespace FiniteModuleRep

/-- Natural automorphisms of the identity act by units, recovered on the forgetful functor. -/
def unitOfIdAut (θ : 𝟭 (FiniteModuleRep k H) ≅ 𝟭 _) : Hˣ :=
  (BialgebraTwist.actionAut k H).symm (Aut.of <|
    (forget k H).leftUnitor.symm ≪≫ Functor.isoWhiskerRight θ (forget k H) ≪≫ (forget k H).leftUnitor)

theorem unitOfIdAut_action (θ : 𝟭 (FiniteModuleRep k H) ≅ 𝟭 _) (X : FiniteModuleRep k H) :
    X.ρ (unitOfIdAut θ).val = (θ.hom.app X).hom.hom := by
  rw [← BialgebraTwist.actionAut_app, unitOfIdAut, MulEquiv.apply_symm_apply]
  simp

theorem unitOfIdAut_central (θ : 𝟭 (FiniteModuleRep k H) ≅ 𝟭 _) (a : H) :
    Commute (unitOfIdAut θ).val a := by
  apply action_ext k H
  intro X
  rw [map_mul, map_mul, unitOfIdAut_action]
  exact LinearMap.ext ((θ.hom.app X).comm a)

end FiniteModuleRep

namespace QuasitriangularStructure
variable (q : QuasitriangularStructure k H)

/-- Ribbon structures for the specified R-matrix and its induced rigidity. -/
abbrev RepRibbon :=
  letI := braidedCategory q
  letI := rigidCategory q.antipode_bijective
  RibbonStructure (FiniteModuleRep k H)

/-- The inverse of the unit acting by the categorical twist satisfies EGNO's ribbon equations. -/
def ribbonElementOfStructure (s : q.RepRibbon) : q.RibbonElement := by
  letI := braidedCategory q
  letI := rigidCategory q.antipode_bijective
  let u := unitOfIdAut s.θ
  have acts (X : FiniteModuleRep k H) : (s.θ.hom.app X).hom.hom = X.ρ u.val :=
    (unitOfIdAut_action s.θ X).symm
  have hc (a : H) : Commute u.val a := unitOfIdAut_central s.θ a
  refine ⟨u⁻¹, fun a => (hc a).units_inv_left, ?_, ?_⟩
  · apply (q.ribbon_comul_iff u⁻¹ (fun a => (hc a).units_inv_left)).2
    exact tensorAction_ext k H fun X Y => (balancing_iff_action q s.θ u.val acts X Y).1 (s.tensor X Y)
  · apply antipode_inv_of_fixed u
    apply action_ext k H
    intro X
    apply LinearMap.ext
    intro x
    apply (Module.Basis.ofVectorSpace k X.V).eval_injective
    refine LinearMap.ext fun φ => ?_
    have e := congrArg (fun f => (show Module.Dual k X.V from f.hom.hom φ) x) (s.ribbon X)
    have t := rightAdjointMate_apply (s.θ.hom.app X) φ x
    change φ (X.ρ (HopfAlgebra.antipode k u.val) x) = φ (X.ρ u.val x)
    calc
      _ = (show Module.Dual k X.V from (Xᘁ).ρ u.val φ) x := rfl
      _ = _ := (congrArg (fun f : Module.End k (Xᘁ).V =>
        (show Module.Dual k X.V from f φ) x) (acts Xᘁ).symm).trans <|
          e.symm.trans <| t.trans (congrArg (fun f : Module.End k X.V => φ (f x)) (acts X))

omit [FiniteDimensional k H] in
private theorem ribbonElement_ext {r s : q.RibbonElement} (h : r.v = s.v) : r = s := by
  cases r
  cases s
  cases h
  rfl

/-- Ribbon elements classify ribbon structures on the fixed braided category of
finite-dimensional representations (EGNO 8.11.2, with the inverse convention). -/
def ribbonElementEquiv : q.RibbonElement ≃ q.RepRibbon := by
  letI := braidedCategory q
  letI := rigidCategory q.antipode_bijective
  exact {
  toFun := RibbonElement.toRibbonStructure
  invFun := q.ribbonElementOfStructure
  left_inv r := by
    have hv : unitOfIdAut r.toRibbonStructure.θ = r.v⁻¹ :=
      Units.ext (action_ext k H fun X => (unitOfIdAut_action _ X).trans (r.toRibbonStructure_hom_app X))
    apply ribbonElement_ext q
    exact (congrArg Inv.inv hv).trans (inv_inv _)
  right_inv s := by
    apply RibbonStructure.ext_twist
    apply Iso.ext
    ext X : 2
    apply hom_ext
    apply ModuleCat.hom_ext
    exact unitOfIdAut_action s.θ X }

end QuasitriangularStructure
end CatLib
