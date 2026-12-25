/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:39:13 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Degeneracies
public import CatLib.Algebra.Cosimplicial.AbelianComparison


/-! # Tensor automorphisms and the ordinary cohomology of central units

The groups in the paper are computed from actual automorphisms of
ordinary tensor powers, in every nonnegative degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}
open CatLib.TensorNerve
variable {S : Type u} [Ring S] [Algebra k S] {m : ℕ}
local notation "𝓑" => Modules k R

open CatLib.Cosimplicial SimplexCategory Simplicial
local notation "F" => 𝟭 (Modules k R)
variable (k R)

/-- The cosimplicial abelian group of units of the centres. -/
def centralUnits : CosimplicialObject CommGrpCat.{u} where
  obj I := CommGrpCat.of (centre k R I.len)ˣ
  map f := CommGrpCat.ofHom (Units.map (centreMap k R f.toOrderHom).toMonoidHom)
  map_id _ := CommGrpCat.hom_ext (MonoidHom.ext fun x => Units.ext (centreMap_id x.val))
  map_comp f g := CommGrpCat.hom_ext (MonoidHom.ext fun x =>
    Units.ext (centreMap_comp f.toOrderHom g.toOrderHom x.val))

/-- Units give exactly the invertible natural transformations. -/
def powerUnits : GroupIso (Cosimplicial.Abelian.group (centralUnits k R)) (powerGroup (F)) :=
  (powerComparison k R).group.trans (unitsCoordinates (F) k)

theorem powerUnits_apply (n : ℕ) (x : (centre k R n)ˣ) :
    ((powerUnits k R).app ⦋n⦌ x : Aut (TensorNerve.power (F) n)).toEnd =
      powerEquiv k R n x.val := rfl

theorem powerCommutative (n : ℕ) : GroupCommutativeTo n (powerGroup (F)) :=
  (powerUnits k R).commutative (Cosimplicial.Abelian.commutative _ n)

/-- Automorphisms in degree zero with equal cofaces. -/
abbrev hZero := cycles (powerCommutative k R 0) (le_refl 0)

/-- The group of gauge classes for degree n+1. -/
abbrev hSucc (n : ℕ) := CohomologyGroup (powerCommutative k R (n+1)) (m := n) (le_refl _)

/-- The usual cohomology of the cosimplicial group of central units. -/
abbrev cohomology (n : ℕ) := Cosimplicial.Abelian.H (centralUnits k R) n

def zeroComparison : hZero k R ≃* Multiplicative (cohomology k R 0) :=
  ((powerUnits k R).symm.cycleSubgroup (powerCommutative k R 0)
    (Cosimplicial.Abelian.commutative _ 0) (le_refl _) (le_refl _)).trans
      (Cosimplicial.Abelian.zeroEquiv _)

/-- Davydov's identification in every positive degree. -/
def cohomologyComparison (n : ℕ) :
    hSucc k R n ≃* Multiplicative (cohomology k R (n+1)) :=
  ((powerUnits k R).symm.quotient (powerCommutative k R (n+1))
    (Cosimplicial.Abelian.commutative _ (n+1)) (le_refl _) (le_refl _)).trans
      (Cosimplicial.Abelian.cohomologyEquiv _ n)

end CatLib.BimodulePowers
