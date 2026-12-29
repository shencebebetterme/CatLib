/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:27:25 +08:00
-/
import CatLib.FusionCategory.Witt.AdjointCoordinates

/-! # Adjoints as independent ordinary and super-Witt generators -/

noncomputable section
open CatLib CatLib.Witt CatLib.FusionCenter
open scoped DirectSum
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y : Model ℂ}

section Two
open SlTwo
variable {ℓ : ℕ} (odd : ℓ % 2 = 1) (pos : 3 ≤ ℓ) (e : Fin (ℓ/2+1) ≃ SimpleClass X.C)
    (h : categoryTable ℂ e = evenTable ℓ) (f : Fin (ℓ/2+1) ≃ SimpleClass Y.C)
    (g : categoryTable ℂ f = evenTable ℓ)
include odd pos h

example : addOrderOf (classOf X) = 0 ∧
    ∀ n, IsCompletelyAnisotropic ℂ (X.tensorPower n).C := by
  have z := even_witt_order odd pos e h
  refine ⟨z,fun n => ((even_propertyS odd pos e h).power_anisotropic_iff n).mpr (.inr ?_)⟩
  intro u
  have s := even_propertyS odd pos e h
  have t := s.order_two_iff.mpr ((s.neg_iff s).mp u)
  omega

include g in
example : classOf X = -classOf Y ↔
    evenOrientation odd pos e h inferInstance = (evenOrientation odd pos f g inferInstance)⁻¹ :=
  even_witt_neg_iff odd pos e h f g

end Two

section Three
open AdjointThreeFour

example {e : Fin 5 ≃ SimpleClass X.C} (h : categoryTable ℂ e = rule)
    {f : Fin 5 ≃ SimpleClass Y.C} (g : categoryTable ℂ f = rule)
    (r : RibbonStructure X.C) (s : RibbonStructure Y.C) :
    addOrderOf (classOf X) = 0 ∧
    (classOf X = classOf Y ↔ twistScalar ℂ r (e 3) = twistScalar ℂ s (f 3)) :=
  ⟨witt_order h,witt_eq_iff h g r s⟩

end Three

example (f : ℕ ↪ ℕ) (i : Adjoint.Index f) (m : ℤ) :
    (Adjoint.superCoordinates f (DirectSum.of (fun _ => ℤ) i m)).val =
      m • SuperWitt.baseChange ℂ (classOf (Adjoint.generator f i)) :=
  Adjoint.superCoordinates_of f i m

example : Nat.card (Adjoint.Index Adjoint.smallLevels) = 16 ∧
    Disjoint (Adjoint.subgroup Adjoint.allLevels) (pointedSubgroup ℂ ⊔ isingSubgroup ℂ) :=
  ⟨Adjoint.small_rank,Adjoint.disjoint _⟩
