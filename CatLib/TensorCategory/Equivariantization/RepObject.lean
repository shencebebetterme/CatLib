/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:40:47 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.CopowerTensor
public import CatLib.TensorCategory.Equivariantization.RepFrame
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The object of the center attached to a representation

For a linear tensor action on `C`, the copower `V ⊙ 𝟙` lies in `Cᴳ` with
the action `g ⋅ ι(v) = ι(ρ(g)v)`. Its canonical crossing with any `X` moves
each copy of the unit by `λ_X ≫ ρ_X⁻¹`. This works for arbitrary groups.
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

/-- The original action on the vector space, as a linear automorphism. -/
def representationIso (V : FDRep k G) (g : G) : V ≃ₗ[k] V :=
  LinearEquiv.ofBijective (V.ρ g) (Representation.apply_bijective V.ρ g)

/-- The equivariance isomorphism on the copower acts on vectors by `ρ(g)`. -/
def actionIso (V : FDRep k G) (g : G) : (act C g).obj (P V) ≅ (P V) :=
  FiniteCopower.mapIso k V (U) (act C g) ((I).u g) (representationIso V g)

@[reassoc] theorem action_ι (V : FDRep k G) (g : G) (v : V) :
    (act C g).map ((j V) v) ≫ (actionIso C V g).hom = ((I).u g).hom ≫ (j V) (V.ρ g v) :=
  FiniteCopower.map_ι_mapIso_hom k V (U) (act C g) ((I).u g) (representationIso V g) v

/-- A representation as an equivariant sum of copies of `𝟙`. -/
def object (V : FDRep k G) : E where
  obj := P V
  u := actionIso C V
  mul g h := by
    apply FiniteCopower.map_hom_ext k V (U) (act C h ⋙ act C g)
    intro v
    rw [(mulIso C g h).hom.naturality_assoc, action_ι]
    change (act C g).map ((act C h).map ((j V) v)) ≫ _ = _
    rw [← Category.assoc, ← Functor.map_comp, action_ι, Functor.map_comp, Category.assoc,
      action_ι, ← Category.assoc, (I).mul, Category.assoc, map_mul]
    rfl

/-- The translated column is the column of `ρ(g)v`. -/
theorem translate_ι (V : FDRep k G) (g : G) (v : V) :
    translate g (I) (object C V) ((j V) v) = (j V) (V.ρ g v) := by
  change ((I).u g).inv ≫ (act C g).map ((j V) v) ≫ (actionIso C V g).hom = _
  rw [action_ι, Iso.inv_hom_id_assoc]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The canonical unit crossing is equivariant on the entire copower. -/
theorem crossing_fixed (V : FDRep k G) (X : E) (g : G) :
    translate g (object C V ⊗ X) (X ⊗ object C V)
      (FiniteCopower.unitCrossing k V X.obj).hom = (FiniteCopower.unitCrossing k V X.obj).hom := by
  apply FiniteCopower.hom_ext_right k V (U) X.obj
  intro v
  obtain ⟨w,rfl⟩ := (Representation.apply_bijective V.ρ g).surjective v
  rw [← translate_ι C V g, ← translate_right g (I) (object C V) X,
    ← translate_comp g ((I) ⊗ X) (object C V ⊗ X) (X ⊗ object C V),
    FiniteCopower.ι_unitCrossing, translate_right, translate_ι]
  erw [FiniteCopower.ι_unitCrossing,
    translate_comp g ((I) ⊗ X) X, translate_comp g X (X ⊗ (I)),
    translate_left g X (I) (object C V), translate_ι]
  erw [translate_hom g (λ_ X).hom, translate_hom g (ρ_ X).inv]
  rfl

/-- Move the unit copies through `X` by the two unitors in `Cᴳ`. -/
def crossing (V : FDRep k G) (X : E) : object C V ⊗ X ≅ X ⊗ object C V :=
  EquivariantObject.isoMk (FiniteCopower.unitCrossing k V X.obj)
    (fun g => (invariant_iff g _ _ _).mp (crossing_fixed C V X g))

/-- The unit crossing on a column of the copower. -/
@[reassoc] theorem ι_crossing (V : FDRep k G) (v : V) (X : E) :
    (j V) v ▷ X.obj ≫ (crossing C V X).hom.hom =
      (λ_ X.obj).hom ≫ (ρ_ X.obj).inv ≫ X.obj ◁ (j V) v :=
  FiniteCopower.ι_unitCrossing k V X.obj v

/-- The half-braiding on `V ⊙ 𝟙` uses no braiding on `C`. -/
def half (V : FDRep k G) : HalfBraiding (object C V) where
  β := crossing C V
  naturality {X Y} f := by
    apply Hom.ext
    change (𝟙 (P V) ⊗ₘ f.hom) ≫ (crossing C V Y).hom.hom =
      (crossing C V X).hom.hom ≫ (f.hom ⊗ₘ 𝟙 (P V))
    erw [id_tensorHom, tensorHom_id]
    apply FiniteCopower.hom_ext_right k V (U) X.obj
    intro v
    erw [← whisker_exchange_assoc, ι_crossing, ι_crossing_assoc, whisker_exchange]
    monoidal
  monoidal X Y := by
    apply Hom.ext
    change (crossing C V (X ⊗ Y)).hom.hom = (α_ (P V) X.obj Y.obj).inv ≫
      ((crossing C V X).hom.hom ⊗ₘ 𝟙 Y.obj) ≫ (α_ X.obj (P V) Y.obj).hom ≫
      (𝟙 X.obj ⊗ₘ (crossing C V Y).hom.hom) ≫ (α_ X.obj Y.obj (P V)).inv
    rw [tensorHom_id, id_tensorHom]
    apply FiniteCopower.hom_ext_right k V (U) (X.obj ⊗ Y.obj)
    intro v
    erw [ι_crossing C V v (X ⊗ Y), associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, ι_crossing, comp_whiskerRight, comp_whiskerRight,
      Category.assoc, Category.assoc, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, ι_crossing]
    change (λ_ (X.obj ⊗ Y.obj)).hom ≫ (ρ_ _).inv ≫ _ = _
    monoidal

/-- The central object associated with `V ∈ Repₖ(G)`. -/
def central (V : FDRep k G) : Center (E) := ⟨object C V, half C V⟩

end CatLib.EquivariantObject.RegularRep
