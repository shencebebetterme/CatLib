/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:20:29 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepSquare
public import CatLib.TensorCategory.Equivariantization.TensorComparisons

/-!
# Coherence over the canonical copy of representations

The square for `Fᴳ` is compatible with equivariant monoidal natural
transformations, identities and composition. These identities are checked
before forgetting any information by testing on the individual columns.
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

variable [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] [MonoidalLinear k D]
  (hF : ∀ g : G, (lineatorIso F.toFunctor g).hom.IsMonoidal)

local notation "J" => functor k G C
local notation "K" => functor k G D

variable (k)

/-- A monoidal equivariant transformation is carried to a transformation
over `Repₖ(G)`. -/
theorem comparison_transformation {Q : ModuleFunctor (Discrete G) C D}
    [Q.toFunctor.Monoidal] [Q.toFunctor.Additive] [Q.toFunctor.Linear k]
    (hQ : ∀ g : G, (lineatorIso Q.toFunctor g).hom.IsMonoidal)
    (e : F ⟶ Q) [e.hom.IsMonoidal] (V : FDRep k G) :
    (comparison F k hF).hom.app V ≫ (mapTransformation e).app ((J).obj V).1 =
      (comparison Q k hQ).hom.app V := by
  apply Hom.ext
  change (comparisonBase F V).hom ≫ e.hom.app (PC V) = (comparisonBase Q V).hom
  apply FiniteCopower.hom_ext k
  intro v
  rw [ι_comparisonBase_assoc, ι_comparisonBase, e.hom.naturality, ← Category.assoc,
    NatTrans.IsMonoidal.unit]

variable (C) in
/-- The comparison for the identity functor agrees with the identity of
the representation embedding after the canonical identification. -/
theorem comparison_id (V : FDRep k G) :
    let F₀ := ModuleFunctor.id (Discrete G) C
    letI : F₀.toFunctor.Monoidal := (inferInstance : (𝟭 C).Monoidal)
    letI : F₀.toFunctor.Additive := (inferInstance : (𝟭 C).Additive)
    letI : F₀.toFunctor.Linear k := (inferInstance : (𝟭 C).Linear k)
    (comparison F₀ k (id_lineator_monoidal C)).hom.app V ≫ (mapIdIso G C).hom.app ((J).obj V).1 =
      𝟙 ((J).obj V).1 := by
  let F₀ := ModuleFunctor.id (Discrete G) C
  let : F₀.toFunctor.Monoidal := (inferInstance : (𝟭 C).Monoidal)
  let : F₀.toFunctor.Additive := (inferInstance : (𝟭 C).Additive)
  let : F₀.toFunctor.Linear k := (inferInstance : (𝟭 C).Linear k)
  apply Hom.ext
  change (comparisonBase F₀ V).hom ≫ 𝟙 _ = 𝟙 (PC V)
  apply FiniteCopower.hom_ext k
  intro v
  rw [Category.comp_id, ι_comparisonBase, Category.comp_id]
  exact Category.id_comp _

variable {P : Type*} [Category* P] [CategoricalGroupAction G P]
  [MonoidalCategory P] [Preadditive P] [Linear k P] [HasFiniteBiproducts P]
  [MonoidalGroupAction G P] [∀ g : G, (act P g).Additive] [∀ g : G, (act P g).Linear k]
  [MonoidalPreadditive P] [MonoidalLinear k P] (Q : ModuleFunctor (Discrete G) D P)
  [Q.toFunctor.Monoidal] [Q.toFunctor.Additive] [Q.toFunctor.Linear k]
  (hQ : ∀ g : G, (lineatorIso Q.toFunctor g).hom.IsMonoidal)

/-- The representation comparison for `Q ∘ F` is the pasted pair of
comparisons for `F` and `Q`. -/
theorem comparison_comp (V : FDRep k G) :
    letI : (F.comp Q).toFunctor.Monoidal := inferInstanceAs (F.toFunctor ⋙ Q.toFunctor).Monoidal
    letI : (F.comp Q).toFunctor.Additive := inferInstanceAs (F.toFunctor ⋙ Q.toFunctor).Additive
    letI : (F.comp Q).toFunctor.Linear k := (inferInstance : (F.toFunctor ⋙ Q.toFunctor).Linear k)
    (comparison (F.comp Q) k (fun g => lineatorIso_comp_monoidal F Q g (hF g) (hQ g))).hom.app V ≫
      (mapCompIso F Q).hom.app ((J).obj V).1 =
        (comparison Q k hQ).hom.app V ≫ (mapFunctor Q).map ((comparison F k hF).hom.app V) := by
  let : (F.comp Q).toFunctor.Monoidal := inferInstanceAs (F.toFunctor ⋙ Q.toFunctor).Monoidal
  let : (F.comp Q).toFunctor.Additive := inferInstanceAs (F.toFunctor ⋙ Q.toFunctor).Additive
  let : (F.comp Q).toFunctor.Linear k := (inferInstance : (F.toFunctor ⋙ Q.toFunctor).Linear k)
  apply Hom.ext
  change (comparisonBase (F.comp Q) V).hom ≫ 𝟙 _ =
    (comparisonBase Q V).hom ≫ Q.toFunctor.map (comparisonBase F V).hom
  apply FiniteCopower.hom_ext k
  intro v
  rw [Category.comp_id, ι_comparisonBase, ι_comparisonBase_assoc, ← Q.toFunctor.map_comp,
    ι_comparisonBase, Q.toFunctor.map_comp, ← Category.assoc]
  rfl

end RegularRep
end CatLib.EquivariantObject
