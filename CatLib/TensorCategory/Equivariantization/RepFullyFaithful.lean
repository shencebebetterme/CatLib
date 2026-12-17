/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:51:13 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepFrame

/-!
# Recovering the representation from its equivariant copower

When `End(𝟙) = k`, the columns identify `V` with `Hom(𝟙,K(V))`. Under this
identification equivariant arrows are precisely intertwiners. This proves
full faithfulness both in `Cᴳ` and in its center for any choice of frame.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.RepFrame
open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] {C : Type*} [Category* C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [CategoricalGroupAction G C]
  [MonoidalGroupAction G C] {K : FDRep k G ⥤ Center (EquivariantObject G C)} [K.Monoidal]
  (a : RepFrame K) (scalar : Function.Bijective (algebraMap k (End (𝟙_ C))))

local notation "E" => EquivariantObject G C
local notation "L" => K ⋙ Center.forget (E)

include scalar in
/-- Every map from `𝟙` to the copower is a unique column. -/
theorem ι_bijective (V : FDRep k G) : Function.Bijective (a.ι V) := by
  let b := Module.finBasis k V
  constructor
  · intro v w h
    apply b.repr.injective
    ext i
    apply scalar.1
    have h' : (b.coord i) v • 𝟙 (𝟙_ C) = (b.coord i) w • 𝟙 (𝟙_ C) := by
      rw [← a.pair, ← a.pair, h]
    exact congrArg End.of h'
  · intro p
    choose r hr using fun i => scalar.2 (End.of (p ≫ a.π V (b.coord i)))
    have t (i) : r i • 𝟙 (𝟙_ C) = p ≫ a.π V (b.coord i) := congrArg End.asHom (hr i)
    refine ⟨∑ i, r i • b i, ?_⟩
    conv_rhs => rw [← Category.comp_id p, ← a.total V b, Preadditive.comp_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ← Category.assoc, ← t, Linear.smul_comp, Category.id_comp]

/-- The representation underlying the equivariant copower is `Hom(𝟙,K(V))`. -/
def vectorEquiv (V : FDRep k G) : V ≃ₗ[k] (𝟙_ C ⟶ (K.obj V).1.obj) :=
  LinearEquiv.ofBijective (a.ι V) (a.ι_bijective scalar V)

variable {V W : FDRep k G}

/-- An equivariant map induces a linear map between the coefficient spaces. -/
def coefficient (f : (K.obj V).1 ⟶ (K.obj W).1) : V →ₗ[k] W :=
  (a.vectorEquiv scalar W).symm.toLinearMap ∘ₗ
    Linear.rightComp k (𝟙_ C) f.hom ∘ₗ a.ι V

theorem ι_coefficient (f : (K.obj V).1 ⟶ (K.obj W).1) (v : V) :
    a.ι W (a.coefficient scalar f v) = a.ι V v ≫ f.hom :=
  (a.vectorEquiv scalar W).apply_symm_apply _

/-- Taking coefficients recovers the intertwiner from its map of copowers. -/
def preimage (f : (K.obj V).1 ⟶ (K.obj W).1) : V ⟶ W where
  hom := InducedCategory.homMk (ModuleCat.ofHom (a.coefficient scalar f))
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change a.coefficient scalar f (V.ρ g v) = W.ρ g (a.coefficient scalar f v)
    apply (a.ι_bijective scalar W).1
    rw [a.ι_coefficient, ← a.action, ← a.action, a.ι_coefficient,
      translate_comp g (𝟙_ (E)) (K.obj V).1 (K.obj W).1, translate_hom]

/-- The canonical copy is fully faithful even after forgetting the center. -/
def underlyingFullyFaithful : (L).FullyFaithful where
  preimage f := a.preimage scalar f
  map_preimage {V W} f := by
    apply Hom.ext
    apply a.hom_ext V
    intro v
    change a.ι V v ≫ (K.map (a.preimage scalar f)).f.hom = _
    rw [a.naturality]
    exact a.ι_coefficient scalar f v
  preimage_map {V W} f := by
    apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply (a.ι_bijective scalar W).1
    exact (a.ι_coefficient scalar (K.map f).f v).trans (a.naturality f v)

/-- Full faithfulness of the central functor itself. -/
def fullyFaithful : K.FullyFaithful where
  preimage f := (a.underlyingFullyFaithful scalar).preimage f.f
  map_preimage f := Center.ext _ _ ((a.underlyingFullyFaithful scalar).map_preimage f.f)
  preimage_map f := (a.underlyingFullyFaithful scalar).preimage_map f

end CatLib.EquivariantObject.RepFrame
