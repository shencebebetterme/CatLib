/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 04:04:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularModuleFunctors

/-! # Restricting transformations along an equivalence of module categories

For a module functor `E : M → N` inducing an equivalence, restriction along `E`
identifies equivariant transformations `F → G` with those between `FE` and `GE`.
The equivariance square can be checked on the essential image of `E`.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C M N P : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N] [Category* P]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N] [MonoidalLeftAction C P]

/-- Precompose module functors and their equivariant transformations with `E`. -/
def precompose (E : ModuleFunctor C M N) (P : Type*) [Category* P] [MonoidalLeftAction C P] :
    ModuleFunctor C N P ⥤ ModuleFunctor C M P where
  obj := E.comp
  map := whiskerLeft E
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

variable (E : ModuleFunctor C M N) {F G : ModuleFunctor C N P}

/-- Given an essentially surjective module functor, the module square for `a : F → G`
follows from the square for its restriction to `M`. -/
theorem equivariant_of_whiskerLeft [E.toFunctor.EssSurj] (a : F.toFunctor ⟶ G.toFunctor)
    (w : IsModuleNatTrans C (F := (E.comp F).toFunctor) (G := (E.comp G).toFunctor)
      (Functor.whiskerLeft E.toFunctor a)) : IsModuleNatTrans C a := by
  intro X n
  have image (m : M) :
      μₗ F.toFunctor X (E.toFunctor.obj m) ≫ a.app _ = X ⊴ₗ a.app _ ≫ μₗ G.toFunctor X (E.toFunctor.obj m) := by
    apply (cancel_mono (G.toFunctor.map (μₗ E.toFunctor X m))).mp
    rw [Category.assoc, ← a.naturality, ← Category.assoc, Category.assoc (X ⊴ₗ _)]
    exact w X m
  let e := E.toFunctor.objObjPreimageIso n
  apply (cancel_epi ((actionLeft P X).map (F.toFunctor.map e.hom))).mp
  change X ⊴ₗ F.toFunctor.map e.hom ≫ _ = X ⊴ₗ F.toFunctor.map e.hom ≫ _
  rw [μₗ_naturality_right_assoc, a.naturality, ← Category.assoc, image, Category.assoc,
    ← μₗ_naturality_right, ← Category.assoc, ← Category.assoc, ← actionHomRight_comp,
    ← actionHomRight_comp, a.naturality]

/-- When `E` is an equivalence on the underlying categories, restriction along
`E` is fully faithful on the categories of module functors. -/
def precomposeFullyFaithful [E.toFunctor.IsEquivalence] : (precompose E P).FullyFaithful := by
  let W := (Functor.whiskeringLeft M N P).obj E.toFunctor
  exact {
    preimage := fun {F G} a => {
      hom := W.preimage a.hom
      comm := equivariant_of_whiskerLeft E _ (by
        change IsModuleNatTrans C (F := (E.comp F).toFunctor) (G := (E.comp G).toFunctor)
          (W.map (W.preimage a.hom))
        rw [W.map_preimage]
        exact a.comm) }
    map_preimage := fun a => Hom.ext (W.map_preimage a.hom)
    preimage_map := fun a => Hom.ext (W.preimage_map a.hom) }

end CatLib.ModuleFunctor
