/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:27:51 +08:00
-/
module

public import CatLib.Models.Haagerup.Category
public import CatLib.FusionCategory.FusionMultiplicity.PathCoordinates

/-! # The contraction and trivalent channels of the Haagerup generator -/

@[expose] public section
noncomputable section
namespace CatLib.Haagerup
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity Rules
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 780000
local notation "V" => GradedVec.line ℂ (3 : Label)
local notation "v" => lineOne (k:=ℂ) (3 : Label)

abbrev rho : Category := V

def trivalent : rho ⊗ rho ⟶ rho :=
  hom fun d => if h : d = 3 then by
    subst d
    exact (rules.contract 3 3 3 (lineCoord 3) (lineCoord 3)).smulRight v
  else 0

def u : ℂ := (Real.sqrt s : ℂ) / (1 - (s:ℂ))

def cap : rho ⊗ rho ⟶ 𝟙_ Category := u • rules.lineCap 3

def squareVector (d : Label) := rules.pure V V 3 3 d () v v

def left (d x : Label) := rules.pure _ V x 3 d () (squareVector x) v

def right (d x : Label) := rules.rightVector (k:=ℂ) 3 3 3 d x

theorem tri_apply : component trivalent 3 (squareVector 3) = v := by
  have h : rules.allows 3 3 3 () := by decide
  change rules.contract 3 3 3 (lineCoord 3) (lineCoord 3)
    (rules.pure V V 3 3 3 () v v) • v = v
  have eq := rules.contract_pure (k:=ℂ) h (lineCoord 3) (lineCoord 3) v v
  exact (congrArg (· • v) eq).trans (by simp)

theorem cap_apply : component cap 0 (squareVector 0) =
    u • rules.unitGenerator (k:=ℂ) := by
  change component (u • rules.lineCap 3) rules.unit
    (rules.pure V V 3 3 rules.unit rules.unitSlot v v) = _
  rw [component_smul_apply]
  exact congrArg (u • ·) (rules.lineCap_generator (k:=ℂ) 3 (by decide))

theorem tri_off {x : Label} (h : x ≠ 3) : component trivalent x (squareVector x) = 0 :=
  @Subsingleton.elim _ (GradedVec.line_off ℂ h.symm) _ _

theorem cap_off {x : Label} (h : x ≠ 0) : component cap x (squareVector x) = 0 :=
  @Subsingleton.elim _ (GradedVec.line_off ℂ h.symm) _ _

theorem left_tri (d x : Label) :
    component (trivalent ▷ rho) d (left d x) = if x = 3 then squareVector d else 0 := by
  change component (rules.tensorHom trivalent (𝟙 V)) d (rules.pure (show Category from rho ⊗ rho) V x 3 d () (squareVector x) v) = _
  rw [Rules.tensorHom_pure,component_id]
  split
  · subst x; rw [tri_apply]; rfl
  · next h => simp [tri_off h]

theorem right_tri (d x : Label) :
    component (rho ◁ trivalent) d (right d x) = if x = 3 then squareVector d else 0 := by
  change component (rules.tensorHom (𝟙 V) trivalent) d
    (rules.pure V _ 3 x d () v (squareVector x)) = _
  rw [Rules.tensorHom_pure,component_id]
  split
  · subst x; rw [tri_apply]; rfl
  · next h => simp [tri_off h]

theorem left_cap (x : Label) :
    component (cap ▷ rho ≫ (λ_ rho).hom) 3 (left 3 x) = if x = 0 then u • v else 0 := by
  change component (rules.tensorHom cap (𝟙 V) ≫ rules.leftUnitorHom V) 3
    (rules.pure (show Category from rho ⊗ rho) V x 3 3 () (squareVector x) v) = _
  rw [component_comp,Rules.tensorHom_pure,component_id]
  split
  · subst x
    rw [cap_apply,map_smul,LinearMap.smul_apply,map_smul]
    change u • component (rules.leftUnitorHom V) 3
      (rules.pure _ V rules.unit 3 3 rules.unitSlot rules.unitGenerator v) = _
    rw [Rules.leftUnitorHom_pure,Rules.unitCoeff_generator,one_smul]
  · next h => simp [cap_off h]

theorem right_cap (x : Label) :
    component (rho ◁ cap ≫ (ρ_ rho).hom) 3 (right 3 x) = if x = 0 then u • v else 0 := by
  change component (rules.tensorHom (𝟙 V) cap ≫ rules.rightUnitorHom V) 3
    (rules.pure V _ 3 x 3 () v (squareVector x)) = _
  rw [component_comp,Rules.tensorHom_pure,component_id]
  split
  · subst x
    rw [cap_apply,map_smul,map_smul]
    change u • component (rules.rightUnitorHom V) 3
      (rules.pure V _ 3 rules.unit 3 rules.unitSlot v rules.unitGenerator) = _
    rw [Rules.rightUnitorHom_pure,Rules.unitCoeff_generator,one_smul]
  · next h => simp [cap_off h]

theorem move (d y : Label) :
    component (α_ rho rho rho).inv d (right d y) =
      ∑ x : Label, G 3 3 3 d x y • left d x := by
  change component (assocInv recoupling V V V) d (rules.rightVector 3 3 3 d y) = _
  rw [rightVector,Rules.assocInv_pure]
  simp [FusionMultiplicity.Path,Fintype.sum_prod_type]
  rfl

end CatLib.Haagerup
