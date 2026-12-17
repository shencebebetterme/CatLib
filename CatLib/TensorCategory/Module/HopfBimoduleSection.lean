/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:39:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimodule
public import CatLib.TensorCategory.Module.ExactModuleConverse

/-! # Exactness of the exterior inclusions via the unit action

Evaluating the action of a tensor category at a nonzero module object
is faithful and exact. Thus any section of this action is faithful,
linear and exact. The quasi-tensor structure of the left inclusion in
EGNO 7.18 needs only its two tensor comparison isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe v
variable (k : Type*) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k E]
    [MonoidalLeftAction E C] [LinearModuleCategory E C k]

local notation "U" => actionRight E (𝟙_ C)

include k in
/-- Evaluating the action at the unit of the module category is faithful. -/
theorem unitAction_faithful : (U).Faithful := by
  have := RingCategory.simpleUnit (C := C) k
  have := RingCategory.simpleUnit (C := E) k
  let : (U).Additive := Functor.additive_of_preserves_binary_products _
  exact faithful_of_detects_zero U
    (actionRight_detects_zero (C := E) (𝟙_ C) (Simple.not_isZero _))

variable {L : C ⥤ E} (s : L ⋙ actionRight E (𝟙_ C) ≅ 𝟭 C)

include k s in
/-- A section of the unit action is additive. -/
theorem sectionAdditive : L.Additive := by
  let : (U).Additive := Functor.additive_of_preserves_binary_products _
  let : (U).Faithful := unitAction_faithful (C := C) (E := E) k
  let : (L ⋙ actionRight E (𝟙_ C)).Additive := Functor.additive_of_iso s.symm
  exact Functor.additive_of_comp_faithful L U

/-- With comparison isomorphisms, any such section is quasi-tensor. -/
def sectionQuasiTensor [L.Additive] (μ : L.prod L ⋙ tensor E ≅ tensor C ⋙ L)
    (ε : 𝟙_ E ≅ L.obj (𝟙_ C)) : QuasiTensorStructure k L := by
  let : (U).Additive := Functor.additive_of_preserves_binary_products _
  let : (U).Faithful := unitAction_faithful (C := C) (E := E) k
  let : (L ⋙ actionRight E (𝟙_ C)).Linear k := Functor.linear_of_iso k s.symm
  refine { faithful := Functor.Faithful.of_comp_iso s
           linear := ?_
           exactSeq := ?_
           tensorIso := μ
           unitIso := ε }
  · constructor
    intro X Y f r
    apply (U).map_injective
    rw [(U).map_smul]
    exact (L ⋙ actionRight E (𝟙_ C)).map_smul r f
  · intro S hs
    apply ShortExact.reflects_shortExact_of_faithful U
    exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso s)).mpr (hs.map_of_exact (𝟭 C))

variable (J : C × C ⥤ E) (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)
local notation "A" => Prod.sectL C (𝟙_ C) ⋙ J

include e in
/-- The left exterior inclusion is additive without any Deligne assumption. -/
theorem leftAdditive : (A).Additive := sectionAdditive k (leftSection J e)

/-- The quasi-tensor structure of the left exterior inclusion. -/
def leftQuasiTensor [(A).Additive] (μ : (A).prod (A) ⋙ tensor E ≅ tensor C ⋙ (A))
    (ε : 𝟙_ E ≅ (A).obj (𝟙_ C)) : QuasiTensorStructure k (A) :=
  sectionQuasiTensor k (leftSection J e) μ ε

end CatLib.HopfBimodule
