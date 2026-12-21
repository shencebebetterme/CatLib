/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 01:58:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne

/-! # Testing right exactness and linearity in an ambient category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

/-- A functor `F` into a full subcategory is right exact and linear whenever
its composite with the inclusion is isomorphic to a right exact linear functor. -/
theorem rightExactLinear_of_fullyFaithful (k : Type*) [Field k]
    {M N V : Type*} [Category* M] [Category* N] [Category* V]
    [Abelian M] [Abelian N] [Abelian V] [Linear k M] [Linear k N] [Linear k V]
    (U : N ⥤ V) [U.Full] [U.Faithful] [U.Linear k] (F : M ⥤ N)
    (G : M ⥤ V) [PreservesFiniteColimits G] [G.Linear k] (e : G ≅ F ⋙ U) :
    rightExactLinear k M N F := by
  let : PreservesFiniteColimits (F ⋙ U) := preservesFiniteColimits_of_natIso e
  let : (F ⋙ U).Linear k := Functor.linear_of_iso k e
  refine ⟨preservesFiniteColimits_of_reflects_of_preserves F U, ⟨fun f r => ?_⟩⟩
  apply U.map_injective
  exact ((F ⋙ U).map_smul r f).trans (U.map_smul r _).symm

end CatLib
