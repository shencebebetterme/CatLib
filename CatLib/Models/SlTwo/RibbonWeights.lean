/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:10:04 +08:00
-/
module

public import CatLib.Models.SlTwo.Adjoint
public import CatLib.Modular.VerlindeOver
public import CatLib.Modular.PositiveTwist

/-! # The standard ribbon structure in the SU(2) weight basis

The vacuum row computes all simple dimensions and their positivity.
The twist is calculated on the homogeneous lines and transported to
simple representatives. The dimension and positivity arguments are
from Ce Shen's EvenModel and IsingGenerator.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace SlTwo
theorem RecouplingData.twistScalar_label {k : ℕ} (D : RecouplingData k) (a : Weight k) :
    twistScalar ℂ D.ribbon (D.labels a) = twist k a := by
  let i : (D.labels a).rep ≅ D.line a := SimpleClass.repOfIso (D.line a)
  exact twistScalar_of_iso (C := D.Category) (k := ℂ) D.ribbon (D.labels a) i (D.twist_line a)

namespace SU2
variable (k : ℕ)

theorem twistScalar_label (a : Weight k) :
    twistScalar ℂ (RibbonCategory.ribbon (C := SU2 k)) (labels k a) = twist k a :=
  (data k).twistScalar_label a

end SU2
end SlTwo

namespace Transitive
open SlTwo SlTwo.SU2
variable (k : ℕ)
local instance numbered : Fintype (SimpleClass (SU2 k)) := Fintype.ofEquiv _ (labels k)
local notation "R" => RibbonCategory.ribbon (C := SU2 k)

theorem weight_dim (i : Weight k) : ribbonSimpleDimension R (labels k i) = qdim k i := by
  have a := congrFun (congrFun (sMatrix_eq k) 0) i
  change (R).sMatrix ℂ (labels k 0) (labels k i) = (qdim k i : ℂ) at a
  rw [label_zero,sMatrix_vacuum_over] at a
  exact a

theorem weight_twist (i : Weight k) : twistScalar ℂ R (labels k i) = twist k i :=
  twistScalar_label k i

end Transitive

namespace SlTwo.SU2
open Transitive
variable (k : ℕ)
local notation "R" => RibbonCategory.ribbon (C:=SU2 k)

theorem standard_positive : PositiveRibbon (R) := by
  apply (positiveRibbon_iff _).mpr
  intro j
  obtain ⟨i,rfl⟩ := (labels k).surjective j
  exact ⟨_,qdim_pos k i,weight_dim k i⟩

end SlTwo.SU2
end CatLib
