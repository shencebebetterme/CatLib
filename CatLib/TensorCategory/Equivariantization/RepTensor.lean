/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:46:13 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepFunctor

/-!
# Tensor comparison for the central representation functor

The map on a pure tensor of columns is `ι(v) ⊗ ι(w) ↦ ι(v ⊗ₜ w)`.
The relative center allows a direct check of centrality on each column.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.RegularRep
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] (C : Type*) [Category* C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]
    [∀ g : G, (act C g).Additive] [∀ g : G, (act C g).Linear k]

local notation "E" => EquivariantObject G C
local notation "U" => (𝟙_ C)
local notation "I" => (𝟙_ E)
local notation "P" V => FiniteCopower.obj k V (𝟙_ C)
local notation "j" V => FiniteCopower.ι k V (𝟙_ C)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

local notation "R" => RelativeCenter (forget G C)
local notation "T" => (𝟙_ (FDRep k G))
local notation "S" => RelativeCenter.push (forget G C)

variable (k) in
/-- Unit comparison in the underlying category, determined by `1 ∈ k`. -/
def unitBase : (U) ≅ FiniteCopower.obj k k (𝟙_ C) where
  hom := FiniteCopower.ι k k (U) 1
  inv := FiniteCopower.π k k (U) LinearMap.id
  hom_inv_id := by rw [FiniteCopower.pair, LinearMap.id_apply, one_smul]
  inv_hom_id := by
    apply FiniteCopower.hom_ext k
    intro a
    rw [FiniteCopower.pair_assoc, LinearMap.id_apply, Linear.smul_comp, Category.id_comp,
      Category.comp_id, ← map_smul, smul_eq_mul, mul_one]

variable (k G) in
/-- The equivariant unit column gives an isomorphism in the center. -/
def unitIso : 𝟙_ (Center (E)) ≅ central C (T) := by
  let e : (I) ≅ object C (T) := EquivariantObject.isoMk (unitBase k C) (fun g =>
    (invariant_iff g (I) (object C (T)) ((j (T)) (1 : k))).mp
      (translate_ι C (T) g (1 : k)))
  let f : 𝟙_ (Center (E)) ⟶ central C (T) := ⟨e.hom, fun X => by
    apply Hom.ext
    change ((j (T)) (1 : k) ⊗ₘ 𝟙 X.obj) ≫ (crossing C (T) X).hom.hom =
      ((λ_ X.obj).hom ≫ (ρ_ X.obj).inv) ≫ (𝟙 X.obj ⊗ₘ (j (T)) (1 : k))
    erw [tensorHom_id, id_tensorHom, ι_crossing, Category.assoc]⟩
  letI : IsIso f.f := e.isIso_hom
  exact Center.isoMk f

variable (V W : FDRep k G)

/-- Tensor comparison before imposing equivariance and centrality. -/
abbrev tensorBase : (P V) ⊗ (P W) ≅ (P (V ⊗[k] W)) :=
  FiniteCopower.tensorIso k V W (U) (U) (λ_ (U))

omit [CategoricalGroupAction G C] [MonoidalGroupAction G C] [∀ g : G, (act C g).Additive]
  [∀ g : G, (act C g).Linear k] in
@[reassoc] theorem ι_tensorBase (v : V) (w : W) :
    ((j V) v ⊗ₘ (j W) w) ≫ (tensorBase C V W).hom =
      (λ_ (U)).hom ≫ (j (V ⊗[k] W)) (v ⊗ₜ[k] w) :=
  FiniteCopower.ι_pairMap k V W (U) (U) (λ_ (U)) v w

/-- Diagonal equivariance of `ι(v ⊗ₜ w)`. -/
theorem tensorBase_fixed (g : G) :
    translate g (object C V ⊗ object C W) (object C (V ⊗ W)) (tensorBase C V W).hom =
      (tensorBase C V W).hom := by
  apply FiniteCopower.tensor_ext k V W (U) (U)
  intro v w
  obtain ⟨v', rfl⟩ := (Representation.apply_bijective V.ρ g).surjective v
  obtain ⟨w', rfl⟩ := (Representation.apply_bijective W.ρ g).surjective w
  rw [← translate_ι C V g, ← translate_ι C W g,
    ← translate_tensor g (I) (object C V) (I) (object C W),
    ← translate_comp g ((I) ⊗ (I)) (object C V ⊗ object C W) (object C (V ⊗ W))]
  erw [ι_tensorBase, translate_tensor, translate_ι, translate_ι, ι_tensorBase,
    translate_comp g ((I) ⊗ (I)) (I), translate_hom g (λ_ (I)).hom, translate_ι]
  rfl

omit [Preadditive C] [HasFiniteBiproducts C] [∀ (g : G), (act C g).Additive] [MonoidalPreadditive C] in
/-- A morphism is central on a given column if its composite with the column
is a morphism from the same source in the relative center. -/
theorem central_on_column {X Y : Center (E)} {B : R} (p : B ⟶ (S).obj X) (q : B ⟶ (S).obj Y)
    (f : X.1 ⟶ Y.1) (h : p.f ≫ f.hom = q.f) (Z : E) :
    p.f ▷ Z.obj ≫ f.hom ▷ Z.obj ≫ ((Y.2.β Z).hom).hom =
      p.f ▷ Z.obj ≫ ((X.2.β Z).hom).hom ≫ Z.obj ◁ f.hom := by
  have hp := p.comm Z
  have hq := q.comm Z
  change p.f ▷ Z.obj ≫ (𝟙 _ ≫ ((X.2.β Z).hom).hom ≫ 𝟙 _) =
    (B.2.β Z).hom ≫ Z.obj ◁ p.f at hp
  change q.f ▷ Z.obj ≫ (𝟙 _ ≫ ((Y.2.β Z).hom).hom ≫ 𝟙 _) =
    (B.2.β Z).hom ≫ Z.obj ◁ q.f at hq
  rw [Category.id_comp, Category.comp_id] at hp hq
  rw [← comp_whiskerRight_assoc, h, hq, ← Category.assoc, hp, Category.assoc,
    ← whiskerLeft_comp, h]

/-- The pure tensor comparison intertwines the half-braidings with every object. -/
def tensorIso : central C V ⊗ central C W ≅ central C (V ⊗ W) := by
  let e : object C V ⊗ object C W ≅ object C (V ⊗ W) :=
    EquivariantObject.isoMk (tensorBase C V W) (fun g =>
      (invariant_iff g _ _ _).mp (tensorBase_fixed C V W g))
  let f : central C V ⊗ central C W ⟶ central C (V ⊗ W) := ⟨e.hom, fun X => by
    apply Hom.ext
    change (e.hom.hom ⊗ₘ 𝟙 X.obj) ≫ ((central C (V ⊗ W)).2.β X).hom.hom =
      ((central C V ⊗ central C W).2.β X).hom.hom ≫ (𝟙 X.obj ⊗ₘ e.hom.hom)
    erw [tensorHom_id, id_tensorHom]
    apply FiniteCopower.map_tensor_ext k V W (U) (U) (tensorRight X.obj)
    intro v w
    let p := (column C V v ⊗ₘ column C W w) ≫
      (RelativeCenter.pushTensorIso (forget G C) (central C V) (central C W)).hom
    let q := (λ_ (𝟙_ (R))).hom ≫ column C (V ⊗ W) (v ⊗ₜ[k] w)
    have hp : p.f = ((j V) v ⊗ₘ (j W) w) := by
      change ((j V) v ▷ (U) ≫ (P V) ◁ (j W) w) ≫ 𝟙 _ = _
      rw [Category.comp_id, tensorHom_def]
    have h := central_on_column C p q e.hom (by rw [hp]; exact ι_tensorBase C V W v w) X
    rw [hp] at h
    exact h⟩
  letI : IsIso f.f := e.isIso_hom
  exact Center.isoMk f


end CatLib.EquivariantObject.RegularRep
