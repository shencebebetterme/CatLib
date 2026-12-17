/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:15:26 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepBraided
public import CatLib.TensorCategory.Equivariantization.MonoidalFunctor

/-!
# Naturality of the canonical representation embedding

For any equivariant linear tensor functor `F : C ⥤ D`, the comparison
`V ⊙ 𝟙_D ≅ F(V ⊙ 𝟙_C)` commutes with the action. Its component at a
vector `v` is the unit comparison of `F` followed by the image of the
column `ι(v)`.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped TensorProduct MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u
variable {G : Type u} [Group G] {C D : Type*} [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    (F : ModuleFunctor (Discrete G) C D)

local notation "L" => F.toFunctor
local notation "E" => EquivariantObject G C
local notation "B" => EquivariantObject G D
local notation "H" => mapFunctor F

/-- An equivariant functor transports the conjugation action on all underlying Hom spaces. -/
theorem translate_map (g : G) (X Y : E) (f : X.obj ⟶ Y.obj) :
    translate g ((H).obj X) ((H).obj Y) ((L).map f) = (L).map (translate g X Y f) := by
  apply (cancel_epi (((H).obj X).u g).hom).mp
  rw [translate, Iso.hom_inv_id_assoc]
  change (act D g).map ((L).map f) ≫ μₗ (L) (Discrete.mk g) Y.obj ≫ (L).map (Y.u g).hom =
    (μₗ (L) (Discrete.mk g) X.obj ≫ (L).map (X.u g).hom) ≫ (L).map (translate g X Y f)
  erw [μₗ_naturality_right_assoc, Category.assoc, ← (L).map_comp, ← (L).map_comp,
    translate, Iso.hom_inv_id_assoc]
  rfl

namespace RegularRep
variable {k : Type u} [Field k]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
  [MonoidalCategory D] [Preadditive D] [Linear k D] [HasFiniteBiproducts D]
  [MonoidalGroupAction G C] [∀ g : G, (act C g).Additive] [∀ g : G, (act C g).Linear k]
  [MonoidalGroupAction G D] [∀ g : G, (act D g).Additive] [∀ g : G, (act D g).Linear k]
  [F.toFunctor.Monoidal] [F.toFunctor.Additive] [F.toFunctor.Linear k]

local notation "U" => (𝟙_ C)
local notation "R" => (𝟙_ D)
local notation "PC" V => FiniteCopower.obj k V (𝟙_ C)
local notation "PD" V => FiniteCopower.obj k V (𝟙_ D)
local notation "j" V => FiniteCopower.ι k V (𝟙_ C)
local notation "i" V => FiniteCopower.ι k V (𝟙_ D)

/-- The underlying scalar change for a representation copower. -/
def comparisonBase (V : FDRep k G) : (PD V) ≅ (L).obj (PC V) :=
  (FiniteCopower.mapIso k V (U) (L) (εIso (L)).symm (LinearEquiv.refl k V)).symm

omit [MonoidalGroupAction G C] [MonoidalGroupAction G D]
  [∀ g : G, (act C g).Additive] [∀ g : G, (act C g).Linear k]
  [∀ g : G, (act D g).Additive] [∀ g : G, (act D g).Linear k] in
@[reassoc] theorem ι_comparisonBase (V : FDRep k G) (v : V) :
    (i V) v ≫ (comparisonBase F V).hom = ε (L) ≫ (L).map ((j V) v) := by
  unfold comparisonBase
  rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, FiniteCopower.map_ι_mapIso_hom]
  change _ = ε (L) ≫ η (L) ≫ (i V) v
  rw [ε_η_assoc]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D]
  (hF : ∀ g : G, (lineatorIso F.toFunctor g).hom.IsMonoidal)

local notation "J" => functor k G C
local notation "K" => functor k G D

include hF in
omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D] in
theorem comparisonBase_fixed (V : FDRep k G) (g : G) :
    translate g (object D V) ((H).obj (object C V)) (comparisonBase F V).hom =
      (comparisonBase F V).hom := by
  apply FiniteCopower.hom_ext k
  intro v
  obtain ⟨w,rfl⟩ := (Representation.apply_bijective V.ρ g).surjective v
  rw [← translate_ι D V g, ← translate_comp g (𝟙_ (B)) (object D V) ((H).obj (object C V)),
    ι_comparisonBase, translate_ι, ι_comparisonBase]
  erw [translate_comp g (𝟙_ (B)) ((H).obj (𝟙_ (E))), translate_hom g (mapUnitIso F hF).hom,
    translate_map F g (𝟙_ (E)) (object C V), translate_ι]
  rfl

/-- The copower comparison as an isomorphism in `Dᴳ`. -/
def comparisonApp (V : FDRep k G) : object D V ≅ (H).obj (object C V) :=
  isoMk (comparisonBase F V) (fun g => (invariant_iff g _ _ _).mp (comparisonBase_fixed F hF V g))

variable (k) in
/-- The canonical copy of `Repₖ(G)` commutes naturally with `Fᴳ`. -/
def comparison :
    (K) ⋙ Center.forget (B) ≅ ((J) ⋙ Center.forget (E)) ⋙ (H) :=
  NatIso.ofComponents (comparisonApp F hF) fun {V W} f => by
    apply Hom.ext
    change onMap D f ≫ (comparisonBase F W).hom =
      (comparisonBase F V).hom ≫ (L).map (onMap C f)
    apply FiniteCopower.hom_ext k
    intro v
    rw [ι_onMap_assoc, ι_comparisonBase, ι_comparisonBase_assoc, ← (L).map_comp, ι_onMap]

end RegularRep
end CatLib.EquivariantObject
