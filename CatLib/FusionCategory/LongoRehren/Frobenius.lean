/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:42:53 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.TurnSum
public import CatLib.TensorCategory.Condensation.SchurSplit

/-! # The dagger Frobenius laws for the Longo–Rehren algebra
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory AdditiveEnvelope MonObj Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

variable {I : Type} [Fintype I] (R : I ≃ SimpleClass C)
local notation "A" => diagonal R
local notation "U" => dagger (counit R) ≫ delta R

theorem create_entry (a b i j : I) :
    ((ρ_ A).inv ≫ A ◁ (U)) a (b,i,j) =
      (𝟙 A) a b ≫ (ρ_ ((A).X b)).inv ≫ (A).X b ◁ cupEntry (R i).rep (R j).rep := by
  let : Unique (𝟙_ (Mat_ (Pairs C))).ι := (inferInstance : Unique PUnit)
  rw [entry_whiskerLeft,Fintype.sum_unique]
  change (ρ_ A).inv a (b,PUnit.unit) ≫ (A).X b ◁ (U) PUnit.unit (i,j) = _
  rw [entry_rightUnitor_inv,cup_entry,assoc]

theorem recover_delta :
    delta R = (ρ_ A).inv ≫ A ◁ (U) ≫ (α_ A A A).inv ≫ dagger (delta R) ▷ A := by
  rw [← assoc,← assoc]
  funext a ⟨k,j⟩
  rw [entry_whiskerRight]
  let g := (((ρ_ A).inv ≫ A ◁ (U)) ≫ (α_ A A A).inv)
  change split (R a).rep (R k).rep (R j).rep =
    ∑ z : I × I, g a (z,j) ≫ dagger (delta R) z k ▷ (A).X j
  erw [Fintype.sum_prod_type,Fintype.sum_eq_single a,← turn_sum R a k j]
  · refine sum_congr rfl fun i _ => ?_
    dsimp only [g]
    rw [entry_associator_inv,create_entry,Mat_.id_apply_self,id_comp,assoc,assoc]
    rfl
  intro b hb
  refine sum_eq_zero fun i _ => ?_
  dsimp only [g]
  rw [entry_associator_inv,create_entry,Mat_.id_apply_of_ne _ _ _ (Ne.symm hb),
    zero_comp,zero_comp,zero_comp]

theorem frobenius : letI := algebra R
    IsBimoduleComultiplication (dagger μ[diagonal R]) := by
  let := algebra R
  apply QuantumSchur.frobenius_of_split (u := U)
  change dagger (dagger (delta R)) = _
  rw [DaggerCategory.dagger_dagger]
  exact recover_delta R

end CatLib.LongoRehren
