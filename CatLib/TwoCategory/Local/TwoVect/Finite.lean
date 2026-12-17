/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:51:41 +08:00
-/
module

public import CatLib.TwoCategory.Local.Simple
public import CatLib.TwoCategory.Local.TwoVect.Comparison
public import CatLib.TwoCategory.TwoVect.Sums

/-! # Finite semisimplicity for internal local functors

The comparison on hom categories is the identity. Consequently the
ordinary theorems on braided module functors supply finite semisimplicity
and adjoints for internal local functors. Simplicity of the regular
module is detected by the tensor unit of the acting category.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u

/-- Object simplicity is invariant under bicategorical equivalence.
The images of the two identities in `X ⟶ Y` are related by the unitors. -/
theorem simpleObject_iff_of_equivalence {B : Type*} [Bicategory B]
    [∀ X Y : B, Abelian (X ⟶ Y)] {X Y : B} (e : Bicategory.Equivalence X Y) :
    SimpleObject X ↔ SimpleObject Y :=
  (simple_obj_iff (postcompEquivalence e X).functor (𝟙 X)).symm.trans
    ((Simple.iff_of_iso (Bicategory.leftUnitor e.hom ≪≫ (Bicategory.rightUnitor e.hom).symm)).trans
      (simple_obj_iff (precompInvEquivalence (reverse e) Y).functor (𝟙 Y)))

namespace TwoVect.LocalModule
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A : TwoVect.{u,u+1} k} [MonoidalCategory A.carrier] [RigidCategory A.carrier]
    [MonoidalPreadditive A.carrier] [IsMultifusionCategory k A.carrier] [BraidedCategory A.carrier]
    (M N : LocalModule A)

local instance bundle : MultifusionCategory k A.carrier :=
  MultifusionCategory.ofExisting k _

instance homAbelian : Abelian (M ⟶ N) :=
  inferInstanceAs (Abelian (M.external ⟶ N.external))

instance homLinear : Linear k (M ⟶ N) :=
  inferInstanceAs (Linear k (M.external ⟶ N.external))

instance homFinite : FiniteAbelianCategory k (M ⟶ N) :=
  inferInstanceAs (FiniteAbelianCategory k (M.external ⟶ N.external))

instance locallyFiniteSemisimple : LocallyFiniteSemisimple k (LocalModule A) where
  whiskerLeft_add {X Y Z} f _ _ u v := LocallyAdditive.whiskerLeft_add
    (X := X.external) (Y := Y.external) (Z := Z.external) f u v
  add_whiskerRight {X Y Z} {_ _} u v f := LocallyAdditive.add_whiskerRight
    (X := X.external) (Y := Y.external) (Z := Z.external) u v f
  whiskerLeft_smul {X Y Z} f _ _ r u := LocallyLinear.whiskerLeft_smul
    (X := X.external) (Y := Y.external) (Z := Z.external) f r u
  smul_whiskerRight {X Y Z} {_ _} r u f := LocallyLinear.smul_whiskerRight
    (X := X.external) (Y := Y.external) (Z := Z.external) r u f
  finite := homFinite
  semisimple {M N} F := BraidedModCat.semisimple M.external N.external F

def liftAdjunction {M N : LocalModule A} {F : M ⟶ N} {G : N ⟶ M}
    (a : Bicategory.Adjunction (show M.external ⟶ N.external from F)
      (show N.external ⟶ M.external from G)) : Bicategory.Adjunction F G :=
  ⟨a.unit, a.counit, a.left_triangle, a.right_triangle⟩

instance hasAdjoints : HasAdjoints (LocalModule A) where
  isLeftAdjoint {M N} F :=
    let d := BraidedModCat.rightAdjointData (M := M.external) (N := N.external) F
    Bicategory.IsLeftAdjoint.mk (liftAdjunction (M := M) (N := N) (F := F) (G := d.1) d.2)
  isRightAdjoint {M N} F :=
    let d := BraidedModCat.leftAdjointData (M := M.external) (N := N.external) F
    Bicategory.IsRightAdjoint.mk (liftAdjunction (M := N) (N := M) (F := d.1) (G := F) d.2)

theorem simple_iff : SimpleObject M ↔ SimpleObject M.base.external :=
  BraidedModCat.simpleObject_iff M.external

/-- Deligne extension of the regular braided module category. -/
def regular : LocalModule A := internalize (A := A) (BraidedModCat.regular k A.carrier)

theorem simple_regular_iff :
    SimpleObject (regular (A := A)) ↔ Simple (𝟙_ A.carrier) :=
  (simpleObject_iff_of_equivalence (externalInternalize (A := A)
    (BraidedModCat.regular k A.carrier))).trans (BraidedModCat.simple_regular_iff k A.carrier)

/-- For simple tensor unit the internal local endomorphisms of the
regular module form a fusion category. -/
@[instance_reducible] def regularFusion [Simple (𝟙_ A.carrier)] :
    FusionCategory k (regular (A := A) ⟶ regular (A := A)) := by
  let : SimpleObject (regular (A := A)) := (simple_regular_iff (A := A)).mpr inferInstance
  exact endFusion k _

end TwoVect.LocalModule
end CatLib.TwoCategory
