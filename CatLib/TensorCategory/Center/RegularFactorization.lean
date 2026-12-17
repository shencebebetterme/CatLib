/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:57:32 +08:00
-/
module

public import CatLib.TensorCategory.Center.RegularCentralSections
public import CatLib.TensorCategory.Center.FactorizationOrder
public import CatLib.TensorCategory.Center.DeligneEquivalence
public import CatLib.TensorCategory.Module.BlockMoritaDualTensor

/-! # Factorization of the center via the regular enveloping action

Compose the equivalence for the center of a Deligne product, the Morita
center action, and the inverse equivalence for regular bimodule functors.
On the two inputs this is precisely the pair of canonical central sections
in reverse order. The Deligne universal property then proves EGNO 8.6.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Linear
variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]

instance FusionCenter.mapEquivalence_linear (F : C ⥤ D)
    [F.Monoidal] [F.IsEquivalence] [F.Linear k] : (mapEquivalence F).Linear k where
  map_smul _ _ := Center.ext _ _ (F.map_smul _ _)

omit [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D] in
instance CenterOpposite.functor_linear : (CenterOpposite.functor C).Linear k where
  map_smul _ _ := Center.ext _ _ rfl

end Linear

namespace InternalHochschild.RegularEnvelopingAction
attribute [local instance] FiniteTensorCategory.reverseTensor
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C E : Type (u+1)} [Category.{u} C] [Category.{u} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k E] [MonoidalLeftAction E C]
    (T : DeligneTensorProduct.{u,u+1} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (r : RegularEnvelopingAction T.tensor.obj) [LinearModuleCategory E C k]

local notation "W" => BimoduleFunctor.regularCenter C
local notation "G" => mapEquivalence (W)
local notation "U" => CenterOpposite.functor C
local notation "H" => centerTranslation T r
local instance (X : E) : PreservesFiniteColimits (actionLeft C X) := (actionLeft_exact X).2
local instance (m : C) : (actionRight E m).Additive := Functor.additive_of_preserves_binary_products _

/-- The comparison with the double center, using the regular module dual. -/
abbrev regularCenterComparison : Center E ⥤ Center (Center C) :=
  moritaCenter T r ⋙ (G).asEquivalence.inverse

instance regularCenterComparison_monoidal : (regularCenterComparison T r).Monoidal := by
  let : (G).asEquivalence.functor.Monoidal := inferInstanceAs (G).Monoidal
  let := (G).asEquivalence.inverseMonoidal
  unfold regularCenterComparison
  infer_instance

instance regularCenterComparison_linear : (regularCenterComparison T r).Linear k := by
  let : (G).asEquivalence.functor.Linear k := inferInstanceAs ((G).Linear k)
  unfold regularCenterComparison
  infer_instance

instance regularCenterComparison_isEquivalence :
    (regularCenterComparison T r).IsEquivalence := by
  have : Simple (𝟙_ C) := RingCategory.simpleUnit k
  have hf := DualModuleCategory.faithful_of_nonzero k (C := E)
    (M := C) ⟨𝟙_ C, Simple.not_isZero _⟩
  have := DualModuleCategory.centerActionIsEquivalenceOfFaithful k hf
  unfold regularCenterComparison
  infer_instance

/-- Reorder the inputs so that the first is the positive central embedding. -/
abbrev reordered : Center C × Center C ⥤ Center C × Center Cᴹᵒᵖ :=
  CategoryTheory.Prod.swap _ _ ⋙ (𝟭 _).prod (U)

/-- The last comparison of EGNO 8.6.3 on exterior tensor products. -/
def regularPairIso :
    reordered (C := C) ⋙ T.centerExterior ⋙ regularCenterComparison T r ≅ pairFunctor (Center C) := by
  let K := T.centerExterior ⋙ regularCenterComparison T r
  exact orderedPairIso (U) K
    (sectionOfComparison (G) (negativeSection T r))
    (sectionOfComparison (G) (positiveSection T r))

variable {P : Type (u+1)} [Category.{u} P] [FiniteTensorCategory k P]
    (S : DeligneTensorProduct.{u,u+1} k (Center C) (Center Cᴹᵒᵖ) P) [S.tensor.obj.Monoidal]

/-- The exterior pairing with the two factors in EGNO's order. -/
def orderedProduct : DeligneTensorProduct.{u,u+1} k (Center C) (Center C) P := by
  let : (U).asEquivalence.functor.Linear k := inferInstanceAs ((U).Linear k)
  let e : Center C ≌ Center C := CategoryTheory.Equivalence.refl
  let : e.functor.Linear k := inferInstanceAs ((𝟭 (Center C)).Linear k)
  exact (S.ofEquivalences e (U).asEquivalence).swap

local instance : FiniteTensorCategory k (Center C) := CentralEnd.finiteTensor k C

include r in
/-- Given models for the two auxiliary Deligne products and the regular
action, the canonical functor for the center is an equivalence. -/
theorem isFactorizable_orderedProduct :
    IsFactorizable k (Center C) (orderedProduct S) := by
  have := T.centerComparison_isEquivalence S
  let L := T.centerComparison S ⋙ regularCenterComparison T r
  apply (isFactorizable_iff_exists_equivalence k (Center C) (orderedProduct S)).mpr
  refine ⟨L.asEquivalence, inferInstanceAs (L.Linear k), ⟨?_⟩⟩
  exact isoWhiskerLeft (reordered (C := C))
    (isoWhiskerRight (T.centerComparisonIso S) (regularCenterComparison T r)) ≪≫
      regularPairIso T r

end InternalHochschild.RegularEnvelopingAction
end CatLib
