/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:36:09 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.ModuleFunctor
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-!
# Equivariantization of tensor functors

If `F` is a tensor functor and every action comparison `S_g F ≅ F T_g`
is monoidal, then `Fᴳ` is a tensor functor with the same tensorators on
underlying objects. Equivariant monoidal transformations descend as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.LaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalGroupAction G C] [MonoidalGroupAction G D]
    (F : ModuleFunctor (Discrete G) C D) [F.toFunctor.Monoidal]
    (hF : ∀ g : G, (lineatorIso F.toFunctor g).hom.IsMonoidal)

local notation "L" => F.toFunctor
local notation "K" => mapFunctor F
local notation "E" => EquivariantObject G C

/-- The tensor unit isomorphism of `F` lifts to an equivariant isomorphism. -/
def mapUnitIso : 𝟙_ (EquivariantObject G D) ≅ (K).obj (𝟙_ E) :=
  isoMk (εIso (L)) (fun g => by
    have e := (hF g).unit
    change (ε (act D g) ≫ (act D g).map (ε (L))) ≫ μₗ (L) (Discrete.mk g) (𝟙_ C) =
      ε (L) ≫ (L).map (ε (act C g)) at e
    apply (cancel_epi (ε (act D g))).mp
    change ε _ ≫ η (act D g) ≫ ε (L) =
      ε _ ≫ (act D g).map (ε (L)) ≫ μₗ (L) (Discrete.mk g) (𝟙_ C) ≫ (L).map (η (act C g))
    rw [ε_η_assoc, ← Category.assoc (ε (act D g)), ← Category.assoc, e, Category.assoc,
      ← Functor.map_comp, ε_η, (L).map_id, Category.comp_id])

/-- The lifted tensorator on `Fᴳ(X) ⊗ Fᴳ(Y)` is the tensorator of `F`. -/
def mapTensorIso (X Y : E) : (K).obj X ⊗ (K).obj Y ≅ (K).obj (X ⊗ Y) :=
  isoMk (μIso (L) X.obj Y.obj) (fun g => by
    have e := (hF g).tensor X.obj Y.obj
    change (μ (act D g) _ _ ≫ (act D g).map (μ (L) _ _)) ≫ μₗ (L) (Discrete.mk g) _ =
      (μₗ (L) (Discrete.mk g) _ ⊗ₘ μₗ (L) (Discrete.mk g) _) ≫
      μ (L) _ _ ≫ (L).map (μ (act C g) _ _) at e
    apply (cancel_epi (μ (act D g) ((L).obj X.obj) ((L).obj Y.obj))).mp
    change μ _ _ _ ≫ (δ (act D g) _ _ ≫
      ((μₗ (L) (Discrete.mk g) X.obj ≫ (L).map (X.u g).hom) ⊗ₘ
        (μₗ (L) (Discrete.mk g) Y.obj ≫ (L).map (Y.u g).hom))) ≫ μ (L) _ _ =
      μ _ _ _ ≫ (act D g).map (μ (L) _ _) ≫ μₗ (L) (Discrete.mk g) (X.obj ⊗ Y.obj) ≫
        (L).map (δ (act C g) _ _ ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom))
    rw [Category.assoc, μ_δ_assoc, ← tensorHom_comp_tensorHom, Category.assoc, μ_natural,
      reassoc_of% e,
      ← Functor.map_comp, μ_δ_assoc])

/-- Tensor structure on `Fᴳ` for a strong monoidal functor with monoidal lineators. -/
@[instance_reducible] def mapFunctorMonoidal : (K).Monoidal := by
  letI : ((K) ⋙ forget G D).LaxMonoidal :=
    inferInstanceAs ((forget G C ⋙ (L)).LaxMonoidal)
  letI : (K).LaxMonoidal := laxMonoidalOfComposite (K) (forget G D) (mapUnitIso F hF).hom
    (fun X Y => (mapTensorIso F hF X Y).hom) (by
      change 𝟙 _ ≫ ε (L) = ε (L) ≫ (L).map (𝟙 _)
      rw [(L).map_id, Category.comp_id, Category.id_comp]) (by
      intro X Y
      change 𝟙 _ ≫ μ (L) X.obj Y.obj = μ (L) X.obj Y.obj ≫ (L).map (𝟙 _)
      rw [(L).map_id, Category.comp_id, Category.id_comp])
  letI : IsIso (ε (K)) := (mapUnitIso F hF).isIso_hom
  letI (X Y : E) : IsIso (μ (K) X Y) := (mapTensorIso F hF X Y).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal _

/-- A monoidal transformation commuting with the actions remains monoidal after descent. -/
theorem mapTransformation_monoidal {H : ModuleFunctor (Discrete G) C D} [H.toFunctor.Monoidal]
    (hH : ∀ g : G, (lineatorIso H.toFunctor g).hom.IsMonoidal)
    (e : F ⟶ H) [e.hom.IsMonoidal] :
    letI := mapFunctorMonoidal F hF
    letI := mapFunctorMonoidal H hH
    (mapTransformation e).IsMonoidal := by
  let := mapFunctorMonoidal F hF
  let := mapFunctorMonoidal H hH
  exact ⟨Hom.ext (NatTrans.IsMonoidal.unit (τ := e.hom)),
    fun X Y => Hom.ext (NatTrans.IsMonoidal.tensor (τ := e.hom) X.obj Y.obj)⟩

end CatLib.EquivariantObject
