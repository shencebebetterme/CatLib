/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:05:34 +08:00
-/
module

public import CatLib.TwoCategory.Local.Finite
public import CatLib.TwoCategory.Local.TwoVect.Finite
public import CatLib.TwoCategory.Modules.Sums

/-! # Local sums and a boundary obstruction in 2Vect

Décoppet–Xu, Definition 3.3.1 and Example 3.3.2. A braided
biequivalence to 2Vect necessarily gives an underlying biequivalence.
The latter alone suffices for the nondegeneracy obstruction below.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

namespace BraidedModCat
variable {C : Type (u+1)} [Category.{u} C] [MultifusionCategory k C] [BraidedCategory C]

/-- Finite object sums for the local module bicategory in the universes
of the Deligne product. The empty family gives its zero object. -/
theorem finiteSums : HasFiniteSums (BraidedModCat.{u,u+1} k C) :=
  hasFiniteSums ModCat.hasFiniteSums

/-- The remaining Cauchy completeness condition concerns only splittings. -/
theorem cauchy_of_splittings (h : IsCondensationComplete (ModCat.{u,u+1} k C)) :
    CauchyComplete (BraidedModCat.{u,u+1} k C) :=
  ⟨finiteSums, condensationComplete h⟩

end BraidedModCat

namespace LocalModule
variable {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [RigidCategory A.carrier]
    [MonoidalPreadditive A.carrier] [IsFusionCategory k A.carrier] [BraidedCategory A.carrier]
local instance fusion : FusionCategory k A.carrier := FusionCategory.ofExisting k _
local instance braidedFusion : BraidedFusionCategory k A.carrier := .ofExisting k _

/-- Restrict the internal regular object to its underlying module, then
conjugate by the comparison and apply right translation. -/
def regularLoops : MugerCenter A.carrier ≌ (regular (A := A) ⟶ regular (A := A)) := by
  let R := BraidedModCat.regular k A.carrier
  let E := reverse (externalInternalize (A := A) R)
  exact (BraidedModCat.regularLoops k A.carrier).trans
    ((postcompEquivalence E R).trans (precompInvEquivalence E (regular (A := A)).external))

/-- The simple-class test applies directly to internal local endomorphisms. -/
theorem rankOne_iff :
    Subsingleton (SimpleClass (regular (A := A) ⟶ regular (A := A))) ↔
      IsMugerNondegenerate A.carrier := by
  let e := (regularLoops (A := A)).symm.trans (BraidedModCat.regularLoops k A.carrier)
  let f := SimpleClass.equivOfEquivalence e
  exact (Equiv.subsingleton_congr f).trans (BraidedModCat.rankOne_iff k A.carrier)

/-- If the entire bicategory of local modules reduces to 2Vect, the
original tensor category has trivial Müger center. -/
theorem nondegenerate_of_biequivalence
    (e : Biequivalence (LocalModule A) (TwoVect.{u,u+1} k)) :
    IsMugerNondegenerate A.carrier := by
  let : SimpleObject (regular (A := A)) :=
    (simple_regular_iff (A := A)).mpr (FusionCategory.simpleUnit k)
  exact (rankOne_iff (A := A)).mp (Nat.card_eq_one_iff_unique.mp
    (BraidedModCat.rank_one_of_biequivalence e (regular (A := A)))).1

end LocalModule
end CatLib.TwoCategory.TwoVect
