/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:36:57 +08:00
-/
module

public import CatLib.TensorCategory.Module.Conjugation

/-! # Reflecting module transformations along a fully faithful functor

Postcomposition by a faithful module functor detects equivariance.
A fully faithful module functor therefore induces a fully faithful
postcomposition functor, including when it is a component inclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M N P : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [Category* P] [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalLeftAction C P]
    (H : ModuleFunctor C N P) [H.toFunctor.Faithful] {F G : ModuleFunctor C M N}

/-- Check the lineator square after composing with a faithful module functor. -/
theorem equivariant_of_whiskerRight (a : F.toFunctor ⟶ G.toFunctor)
    (h : IsModuleNatTrans C (F := (F.comp H).toFunctor) (G := (G.comp H).toFunctor)
      (Functor.whiskerRight a H.toFunctor)) : IsModuleNatTrans C a := by
  intro X m
  apply H.toFunctor.map_injective
  apply (cancel_epi (μₗ H.toFunctor X (F.toFunctor.obj m))).mp
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← μₗ_naturality_right_assoc]
  exact h X m

/-- Full faithfulness lifts through equivariant postcomposition. -/
def postcomposeFullyFaithful [H.toFunctor.Full] :
    (postcompose H M).FullyFaithful := by
  let W := (Functor.whiskeringRight M N P).obj H.toFunctor
  exact {
    preimage := fun {F G} a => {
      hom := W.preimage a.hom
      comm := equivariant_of_whiskerRight H _ (by
        change IsModuleNatTrans C (F := (F.comp H).toFunctor) (G := (G.comp H).toFunctor)
          (W.map (W.preimage a.hom))
        rw [W.map_preimage]
        exact a.comm) }
    map_preimage := fun a => Hom.ext (W.map_preimage a.hom)
    preimage_map := fun a => Hom.ext (W.preimage_map a.hom) }

end CatLib.ModuleFunctor
