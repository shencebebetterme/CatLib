/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:19:21 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.MonoidalComposition
public import CatLib.TensorCategory.Equivariantization.Abelian

/-!
# Tensor comparisons for functorial equivariantization

Equivariantization preserves the linear structure on functors. Its
comparison isomorphisms `Idᴳ ≅ Id` and `(H ∘ F)ᴳ ≅ Hᴳ ∘ Fᴳ` are monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] {C D R : Type*} [Category* C] [Category* D] [Category* R]
  [CategoricalGroupAction G C] [CategoricalGroupAction G D] [CategoricalGroupAction G R]
  (F : ModuleFunctor (Discrete G) C D) (H : ModuleFunctor (Discrete G) D R)

section Linear
variable [Abelian C] [Abelian D]

instance mapFunctorAdditive [F.toFunctor.Additive] : (mapFunctor F).Additive where
  map_add {_ _ f g} := Hom.ext (F.toFunctor.map_add (f := f.hom) (g := g.hom))

instance mapFunctorLinear (k : Type*) [Semiring k] [Linear k C] [Linear k D]
    [∀ g : G, (act C g).Linear k] [∀ g : G, (act D g).Linear k]
    [F.toFunctor.Linear k] : (mapFunctor F).Linear k where
  map_smul f r := Hom.ext (F.toFunctor.map_smul r f.hom)

end Linear

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory R]
    [MonoidalGroupAction G C] [MonoidalGroupAction G D] [MonoidalGroupAction G R]

local notation "U" => ModuleFunctor.id (Discrete G) C

variable (C) in
/-- The identity equivariant functor has monoidal identity lineators. -/
theorem id_lineator_monoidal (g : G) :
    letI : (U).toFunctor.Monoidal := inferInstanceAs (𝟭 C).Monoidal
    (lineatorIso (U).toFunctor g).hom.IsMonoidal := by
  let : (U).toFunctor.Monoidal := inferInstanceAs (𝟭 C).Monoidal
  constructor
  · change (ε (act C g) ≫ (act C g).map (𝟙 _)) ≫ 𝟙 _ = 𝟙 _ ≫ ε (act C g)
    rw [(act C g).map_id, Category.comp_id, Category.comp_id, Category.id_comp]
  · intro X Y
    change (μ (act C g) X Y ≫ (act C g).map (𝟙 _)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ (act C g) X Y
    rw [(act C g).map_id, Category.comp_id, Category.comp_id, id_tensorHom_id, Category.id_comp,
      Category.id_comp]

variable (G C) in
/-- The identity comparison `Idᴳ ≅ Id` respects tensor products. -/
theorem mapIdIso_monoidal :
    letI : (U).toFunctor.Monoidal := inferInstanceAs (𝟭 C).Monoidal
    letI := mapFunctorMonoidal (U) (id_lineator_monoidal C)
    (mapIdIso G C).hom.IsMonoidal := by
  let : (U).toFunctor.Monoidal := inferInstanceAs (𝟭 C).Monoidal
  let := mapFunctorMonoidal (U) (id_lineator_monoidal C)
  constructor
  · apply Hom.ext
    exact Category.id_comp _
  · intro X Y
    apply Hom.ext
    change 𝟙 _ ≫ 𝟙 _ = (𝟙 X.obj ⊗ₘ 𝟙 Y.obj) ≫ 𝟙 _
    rw [id_tensorHom_id]

variable [F.toFunctor.Monoidal] [H.toFunctor.Monoidal]
    (hF : ∀ g : G, (lineatorIso F.toFunctor g).hom.IsMonoidal)
    (hH : ∀ g : G, (lineatorIso H.toFunctor g).hom.IsMonoidal)

/-- The tensorators on the two ways to form `(H ∘ F)ᴳ` agree. -/
theorem mapCompIso_monoidal :
    letI := mapFunctorMonoidal F hF
    letI := mapFunctorMonoidal H hH
    letI : (F.comp H).toFunctor.Monoidal := inferInstanceAs (F.toFunctor ⋙ H.toFunctor).Monoidal
    letI := mapFunctorMonoidal (F.comp H)
      (fun g => lineatorIso_comp_monoidal F H g (hF g) (hH g))
    (mapCompIso F H).hom.IsMonoidal := by
  let := mapFunctorMonoidal F hF
  let := mapFunctorMonoidal H hH
  let : (F.comp H).toFunctor.Monoidal := inferInstanceAs (F.toFunctor ⋙ H.toFunctor).Monoidal
  let := mapFunctorMonoidal (F.comp H)
    (fun g => lineatorIso_comp_monoidal F H g (hF g) (hH g))
  constructor
  · apply Hom.ext
    exact Category.comp_id _
  · intro X Y
    apply Hom.ext
    change (μ H.toFunctor (F.toFunctor.obj X.obj) (F.toFunctor.obj Y.obj) ≫
      H.toFunctor.map (μ F.toFunctor X.obj Y.obj)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ H.toFunctor (F.toFunctor.obj X.obj) (F.toFunctor.obj Y.obj) ≫
        H.toFunctor.map (μ F.toFunctor X.obj Y.obj)
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]

end CatLib.EquivariantObject
