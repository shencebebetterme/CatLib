/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:38:43 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Abelian
public import CatLib.Algebra.Cosimplicial.GroupIso

/-! # Abelian gauge orbits are ordinary cohomology classes

In degree zero the cocycle subgroup itself gives cohomology. In all
positive degrees the kernel of the canonical class map is exactly
the boundary subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

def GroupIso.trans {A : CosimplicialObject GrpCat.{u}} {B : CosimplicialObject GrpCat.{v}}
    {C : CosimplicialObject GrpCat.{w}} (f : GroupIso A B) (g : GroupIso B C) :
    GroupIso A C where
  app I := (f.app I).trans (g.app I)
  natural t x := by
    rw [MulEquiv.trans_apply, g.natural, f.natural, MulEquiv.trans_apply]

namespace Abelian
open Additive Multiplicative
variable (G : CosimplicialObject CommGrpCat.{u}) (n : ℕ)

abbrev subgroup := cycles (commutative G n) (le_refl n)

/-- Read a multiplicative cocycle in the additive kernel. -/
def cycleEquiv : subgroup G n ≃* Multiplicative (Z G n) where
  toFun x := ofAdd ⟨ofMul x.val, (d_zero_iff G n x.val).mpr x.property⟩
  invFun x := ⟨x.toAdd.val.toMul, (d_zero_iff G n _).mp x.toAdd.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The comparison on representatives. -/
def toClass : subgroup G n →* Multiplicative (H G n) :=
  (AddMonoidHom.toMultiplicative (cls G n).toAddMonoidHom).comp (cycleEquiv G n).toMonoidHom

theorem toClass_apply (x : subgroup G n) :
    toClass G n x = ofAdd (cls G n (cycleEquiv G n x).toAdd) := rfl

theorem toClass_surjective : Function.Surjective (toClass G n) := by
  intro y
  obtain ⟨x,hx⟩ := cls_surjective G n y.toAdd
  refine ⟨(cycleEquiv G n).symm (ofAdd x), ?_⟩
  rw [toClass_apply, MulEquiv.apply_symm_apply]
  exact congrArg ofAdd hx

theorem toClass_ker :
    (toClass G (n+1)).ker = (boundary (commutative G (n+1)) (le_refl _)).range := by
  ext x
  rw [MonoidHom.mem_ker, toClass_apply]
  change cls G (n+1) (cycleEquiv G (n+1) x).toAdd = 0 ↔ _
  rw [cls_succ, MonoidHom.mem_range, ofMul.surjective.exists]
  refine exists_congr fun b => ?_
  rw [← toMul.injective.eq_iff, d_product, ← Subtype.val_inj, boundary_apply]
  rfl

/-- Degree zero has no incoming differential. -/
def zeroEquiv : subgroup G 0 ≃* Multiplicative (H G 0) := by
  refine MulEquiv.ofBijective (toClass G 0) ⟨?_, toClass_surjective G 0⟩
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro x hx
  rw [MonoidHom.mem_ker, toClass_apply] at hx
  exact Subtype.ext ((cls_zero G _).mp hx)

/-- The group of gauge classes is isomorphic to the cohomology of the
ordinary alternating coface map complex. -/
def cohomologyEquiv :
    CohomologyGroup (commutative G (n+1)) (m := n) (le_refl _) ≃* Multiplicative (H G (n+1)) :=
  (QuotientGroup.quotientMulEquivOfEq (toClass_ker G n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (toClass_surjective G (n+1)))

theorem cohomologyEquiv_mk (x : subgroup G (n+1)) :
    cohomologyEquiv G n x = toClass G (n+1) x := rfl

end Abelian

/-- An isomorphism on cocycle subgroups, including degree zero. -/
def GroupIso.cycleSubgroup {A : CosimplicialObject GrpCat.{u}}
    {B : CosimplicialObject GrpCat.{v}} (e : GroupIso A B) {m n l : ℕ}
    (h : GroupCommutativeTo n A) (k : GroupCommutativeTo l B) (p : m ≤ n) (q : m ≤ l) :
    cycles h p ≃* cycles k q where
  toEquiv := Equiv.subtypeEquiv (e.app _).toEquiv fun x => (e.cycle_iff x).symm
  map_mul' x y := Subtype.ext (map_mul (e.app _) x.val y.val)

end CatLib.Cosimplicial
