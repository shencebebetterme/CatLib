/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:37:56 +08:00
-/
module

public import CatLib.GroupTheory.LagrangianExtension.Cokernel
public import CatLib.Models.GradedVec.Twist.ExtensionSequence

/-! # The cokernel functor of the forgetful map for Lagrangian extensions -/
@[expose] public section
noncomputable section
namespace CatLib.LagrangianExtension
open SelfDualExt SwapCohomology Additive
universe u
variable {A B k : Type u} [CommGroup A] [CommGroup B] [Field k] [IsAlgClosed k]
  [CharZero k] [Finite B] [Finite A]

abbrev Coker (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :=
  selfDualExt k B ⧸ (forget k B).range

def cokerMap (f : A →* B) : Coker k B →* Coker k A :=
  QuotientGroup.map _ _ (SelfDualExt.restrict f) (by
    intro a h
    change SelfDualExt.restrict f a ∈ (forget k A).range
    rw [range_forget,MonoidHom.mem_ker,obstruction_natural]
    rw [range_forget,MonoidHom.mem_ker] at h
    rw [h]
    rfl)

def cokerEquiv (k B : Type u) [Field k] [CommGroup B] [Finite B] [IsAlgClosed k] [CharZero k] :
    Additive (Coker k B) ≃+ modTwo (Characters k B) :=
  ((QuotientGroup.quotientMulEquivOfEq range_forget).trans
    (QuotientGroup.quotientKerEquivOfSurjective (obstruction k B)
      obstruction_surjective)).toAdditive.trans (signEquiv k B).symm

theorem cokerEquiv_mk (a : selfDualExt k B) :
    cokerEquiv k B (ofMul (QuotientGroup.mk a : Coker k B)) = tate k B (ofMul a) := rfl

theorem coker_natural (f : A →* B) (x : Coker k B) :
    cokerEquiv k A (ofMul (cokerMap f x)) =
      modTwoMap (dualMap k f) (cokerEquiv k B (ofMul x)) := by
  induction x using QuotientGroup.induction_on with | _ a =>
  exact tate_natural f a

theorem tate_exact (a : selfDualExt k B) :
    (∃ X, forget k B X = a) ↔ tate k B (ofMul a) = 0 := by
  rw [tate_zero,← MonoidHom.mem_ker,← range_forget]
  rfl

end CatLib.LagrangianExtension
