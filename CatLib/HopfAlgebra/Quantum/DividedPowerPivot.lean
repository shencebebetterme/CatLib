/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:10:41 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerComparison
public import CatLib.HopfAlgebra.Quantum.TorusPivot
public import CatLib.HopfAlgebra.FiniteModuleRep.Pivot
import Mathlib.RingTheory.Bialgebra.GroupLike

/-! # Toral pivots on the divided-power specialization

Conjugation by a torus word representing twice the Weyl vector agrees
with the square of the antipode on the full specialization, including
the divided powers outside the image of the ordinary presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open HopfAlgebra CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
local notation "S" => Specialized D

/-- Lift a torus word to a unit of the integral form. -/
def integralWord (w : List ι) : (integral D)ˣ :=
  (w.map fun i => (⟨torus D i, torusInv D i,
    Subtype.ext (K_mul_Kinv (generic D) i), Subtype.ext (Kinv_mul_K (generic D) i)⟩ :
      (integral D)ˣ)).prod

theorem integralWord_val (w : List ι) :
    ((integralWord D w).val).val = (torusWord (generic D) w).val ∧
      ((integralWord D w).inv).val = (torusWord (generic D) w).inv := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons i w ih =>
    constructor
    · exact congrArg (K (generic D) i * ·) ih.1
    · exact congrArg (· * Kinv (generic D) i) ih.2

/-- The torus word at the specialized parameter. -/
def specializedWord (w : List ι) : Sˣ := Units.map (specialize D) (integralWord D w)

variable [CharZero k]

theorem specializedWord_groupLike (w : List ι) :
    IsGroupLikeElem k (specializedWord D w).val := by
  induction w with
  | nil =>
    change IsGroupLikeElem k (specialize D 1)
    rw [map_one]
    exact IsGroupLikeElem.one
  | cons i w ih =>
    change IsGroupLikeElem k (specialize D (torus D i * (integralWord D w).val))
    rw [map_mul]
    have h := IsGroupLikeElem.map (fromOrdinaryBialgHom D) (isGroupLike_K D i)
    rw [fromOrdinaryBialgHom_apply, K, fromOrdinary_gen] at h
    exact h.mul ih

theorem antipode_sq_of_wordPairing (w : List ι) (hw : ∀ j, wordPairing D w j = (D.d j : ℤ) * 2)
    (x : S) : antipode k (antipode k x) =
      (specializedWord D w).val * x * (specializedWord D w).inv := by
  induction x using specialized_induction D with
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, add_mul]
  | smul a x hx => rw [map_smul, map_smul, hx, mul_smul_comm, smul_mul_assoc]
  | of_integral x =>
    have e : integralAntipode D (integralAntipode D x) =
        (integralWord D w).val * x * (integralWord D w).inv := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, (integralWord_val D w).1,
        (integralWord_val D w).2]
      exact QuantumGroup.antipode_sq_of_wordPairing (generic D) w hw x.val
    change specializedAntipode D (specializedAntipode D (specialize D x)) = _
    rw [specializedAntipode_apply, specializedAntipode_apply, e, map_mul, map_mul]
    rfl

/-- The induced pivotal structure on finite-dimensional modules. -/
def pivotalOfWord (w : List ι) (hw : ∀ j, wordPairing D w j = (D.d j : ℤ) * 2) :
    PivotalStructure (FiniteModuleRep k S) :=
  FiniteModuleRep.pivotalOfGroupLike (specializedWord D w) (antipode_sq_of_wordPairing D w hw)
    (specializedWord_groupLike D w)

end CatLib.QuantumGroup.Lusztig
