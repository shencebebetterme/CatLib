/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:16:50 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.TurnAdjoint

/-! # Opposite Fourier transforms are projective inverses -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category

set_option backward.isDefEq.respectTransparency false

/-- Reversing all crossings inverts the ribbon twist. -/
def RibbonStructure.reverse {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] (r : RibbonStructure C) : @RibbonStructure C _ _ (reverseBraiding C) _ :=
  @RibbonStructure.mk C _ _ (reverseBraiding C) _
  (@BraidingTwist.mk C _ _ (reverseBraiding C) r.θ.symm (by
    intro X Y
    change r.θ.inv.app (X ⊗ Y) = (doubleBraiding X Y).inv ≫ (r.θ.inv.app X ⊗ₘ r.θ.inv.app Y)
    apply (cancel_epi (r.θ.hom.app (X ⊗ Y))).mp
    have e := r.θ.hom.naturality (doubleBraiding X Y).inv
    simp only [Functor.id_map,Functor.id_obj] at e
    rw [Iso.hom_inv_id_app,← assoc,← e]
    simp only [Functor.id_obj,r.tensor,Iso.inv_hom_id_assoc,tensorHom_comp_tensorHom,
      Iso.hom_inv_id_app,tensorHom_id,id_whiskerRight])) (by
    intro X
    change rightAdjointMate (r.θ.inv.app X) = r.θ.inv.app (Xᘁ)
    apply (cancel_mono (r.θ.hom.app (Xᘁ))).mp
    erw [Iso.inv_hom_id_app,← r.ribbon,← comp_rightAdjointMate,
      Iso.hom_inv_id_app,rightAdjointMate_id]
    rfl)

end CatLib

namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

local notation "R" => reverseBraiding C
local notation "qr" => @Q k _ C _ _ R
local notation "pr" => @insert k _ C _ _ R
local notation "tr" => @test C _ _ R

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "t⁻" => Iso.inv (twistOperator k C r)
local notation "θ" => r.θ.hom.app
local notation "m" => multiply k C
local notation "g" => turn k C

variable {k C} {l : obj k C ⟶ 𝟙_ C}
local notation "s" => fourier k C l
local notation "sr" => @fourier k _ C _ _ R l


include r in
theorem reverse_iso (hh : PerfectEvaluation (m ≫ l)) [IsIso s] : IsIso sr := by
  obtain ⟨z,e⟩ := turn_adjoint hh
  have h : IsIso (z ≫ z) := by rw [turn_adjoint_square r hh e]; infer_instance
  have := mono_of_mono z z
  have := epi_of_epi z z
  let := isIso_of_mono_of_epi z
  rw [reverse_fourier e]
  infer_instance

theorem mixed (h : Invariant k C l) (hh : PerfectEvaluation (m ≫ l)) [IsIso s] :
    ∃ d : kˣ, s ≫ t⁻ ≫ sr = (d : k) • (t ≫ s ≫ t) := by
  let := reverse_iso r hh
  obtain ⟨d,hd⟩ := @gauss_unit k _ C _ _ R r.reverse l h (reverse_iso r hh)
  have u : t⁻ ≫ sr ≫ t⁻ ≫ sr ≫ t⁻ = (d : k) • sr :=
    @modular_braid k _ C _ _ R r.reverse l _ h hd
  obtain ⟨z,e⟩ := turn_adjoint hh
  have hz : IsIso z := by
    have := reverse_iso r hh
    rw [reverse_fourier e] at this
    exact IsIso.of_isIso_comp_right z s
  refine ⟨d,?_⟩
  apply (cancel_epi z).mp
  rw [← assoc,← reverse_fourier e,Linear.comp_smul,← assoc z,turn_adjoint_comm r hh e,
    assoc,← assoc z,← reverse_fourier e]
  apply (cancel_epi t⁻).mp
  apply (cancel_mono t⁻).mp
  simp only [assoc,Linear.comp_smul,Linear.smul_comp,Iso.inv_hom_id_assoc,Iso.hom_inv_id,
    comp_id,u]

include r in
theorem fourier_product (h : Invariant k C l) (hh : PerfectEvaluation (m ≫ l)) [IsIso s] :
    ∃ x : kˣ, sr ≫ s = (x : k) • 𝟙 _ := by
  obtain ⟨d,hd⟩ := mixed r h hh
  obtain ⟨c,hc⟩ := gauss_unit r h
  have u := modular_braid r h hc
  refine ⟨d*c,?_⟩
  apply (cancel_epi (s ≫ t⁻)).mp
  apply (cancel_mono t).mp
  simp only [assoc]
  rw [← assoc t⁻,← assoc s,hd]
  simp only [assoc,Linear.smul_comp,Linear.comp_smul,id_comp,Iso.inv_hom_id,u,
    Units.val_mul,mul_smul,comp_id]

end CatLib.AdjointEnd
