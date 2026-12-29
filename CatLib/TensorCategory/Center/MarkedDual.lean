/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:53:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualLinearAction
public import CatLib.TensorCategory.Module.DoubleCenterTransport
public import CatLib.TensorCategory.Module.RestrictionCenter
public import CatLib.TensorCategory.Module.MoritaCompositionWitness
public import CatLib.FusionCategory.Center.BraidedInduction
public import CatLib.TensorCategory.Module.BlockMoritaFaithful

/-! # Realizing a fixed comparison of centers on a module dual

The center of a left module dual uses the reversed braiding convention.
We keep the comparison itself as part of the problem. Symmetry follows
from the double centralizer theorem, with the second action restricted
along the equivalence realizing the first comparison.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory FusionCenter MonoidallyIsomorphic
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe v
variable (k : Type*) [Field k] {C X : Type v} [Category.{v} C] [Category.{v} X]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k X]
local instance realizationRex {M : Type*} [Category* M] [MonoidalLeftAction C M] (c : C) :
    PreservesFiniteColimits (actionLeft M c) := (actionLeft_exact c).2

/-- A central action realized by a nonzero finite exact module, together
with a tensor equivalence from the prescribed category to the module dual. -/
def RealizesCenterAction (P : Center C ⥤ Center X) [P.Monoidal] : Prop :=
  ∃ (M : Type v) (_ : Category.{v} M) (_ : Abelian M) (_ : Linear k M)
    (_ : MonoidalLeftAction C M) (_ : LinearModuleCategory C M k)
    (_ : FiniteAbelianCategory k M) (_ : IsExactModuleAction C M)
    (_ : ∃ m : M, ¬ IsZero m)
    (F : X ⥤ DualModuleCategory C M k) (_ : F.Monoidal) (_ : F.IsEquivalence)
    (_ : F.Additive) (_ : F.Linear k),
    MonoidallyIsomorphic (centerAction C M k) (P ⋙ mapEquivalence F)

namespace RealizesCenterAction
variable {k} {P : Center C ⥤ Center X} [P.Monoidal]
    (Q : Center X ⥤ Center C) [Q.Monoidal]

/-- A realization in one direction gives one in the opposite direction,
with the central comparison determined by the counit. -/
theorem symm (r : RealizesCenterAction k P) (hc : IsIndecomposableMultitensorCategory C)
    (c : MonoidallyIsomorphic (Q ⋙ P) (𝟭 (Center X))) : RealizesCenterAction k Q := by
  obtain ⟨M, _, _, _, _, _, _, ex, ⟨m,nz⟩, F, _, _, _, _, i⟩ := r
  let D := DualModuleCategory C M k
  let d := finiteMultitensorOfExact k ex
  let := d.rigid
  let := linearModuleCategory k ex
  let := RestrictAction.action F M
  let := RestrictAction.linear (M := M) F k
  let := doubleDualIsEquivalenceOfFaithful k (hc.faithful k m nz)
  let := RestrictAction.restrictionExact_isEquivalence F M M k
  let L := reversedFunctor (RestrictAction.restrictionExact F M M k)
  let : L.IsEquivalence := inferInstanceAs (reversedEquivalence
    (RestrictAction.restrictionExact F M M k).asEquivalence).functor.IsEquivalence
  let : L.Additive := ⟨fun {_ _ _ _} => rfl⟩
  let : L.Linear k := { map_smul f t := rfl }
  let H := doubleDualAction k C M
  let : H.Additive := Functor.additive_of_preserves_binary_products _
  let J := centerAction D M k
  let E := mapEquivalence F
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, RestrictAction.exact F (isExactModuleAction k ex), ⟨m,nz⟩,
    H ⋙ L, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have t : MonoidallyIsomorphic (Q ⋙ centerAction C M k) E :=
    (i.whiskerLeft Q).trans <| (assoc _ _ _).symm.trans <| (c.whiskerRight E).trans
      ⟨E.leftUnitor, inferInstanceAs E.leftUnitor.hom.IsMonoidal⟩
  have u : MonoidallyIsomorphic (E ⋙ J) (Q ⋙ mapEquivalence H) :=
    (t.symm.whiskerRight J).trans <| (assoc _ _ _).trans <|
      (doubleCenter_transport k C M).whiskerLeft Q
  have v : MonoidallyIsomorphic (mapEquivalence H ⋙ mapEquivalence L)
      (mapEquivalence (H ⋙ L)) := ⟨mapEquivalenceComp H L, inferInstance⟩
  exact (RestrictAction.centerAction_compare F M k).trans <|
    (u.whiskerRight _).trans <| (assoc _ _ _).trans (v.whiskerLeft Q)

end RealizesCenterAction
end CatLib
