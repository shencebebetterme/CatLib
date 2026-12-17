/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:54:24 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RegularTranslations
public import CatLib.TensorCategory.Equivariantization.RepFrame
public import CatLib.Models.FiniteGroupRepresentations.RegularAlgebra

/-!
# The image of the regular representation

Under any realization of the canonical representation functor, the function
representation identifies canonically with `Ind(𝟙)` in `Cᴳ`. A basis vector
`δ_g` is sent to the corresponding summand, so the comparison is equivariant
and preserves right translations.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject.RepFrame
open CategoryTheory MonoidalCategory CategoricalGroupAction Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open FiniteGroupRepresentations
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {C : Type*} [Category* C]
    [MonoidalCategory C] [Abelian C] [Linear k C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C]

local notation "E" => EquivariantObject G C
local notation "U" => (𝟙_ C)
local notation "I" => (𝟙_ E)
local notation "R" => regularAlgebra G C
local notation "A" => Mon.X (functionAlgebra k G)
local notation "B" => Pi.basisFun k G

variable {K : FDRep k G ⥤ Center (EquivariantObject G C)} [K.Monoidal] (a : RepFrame K)

/-- Evaluation on `g ∈ G` is the `g`-th coordinate of the regular copower. -/
def toRegular : (K.obj (A)).1.obj ⟶ (R).X.obj :=
  biproduct.lift fun g => a.π (A) (LinearMap.proj g) ≫ ε (act C g)

@[reassoc] theorem toRegular_eval (g : G) :
    a.toRegular ≫ regularEval C g = a.π (A) (LinearMap.proj g) := by
  rw [toRegular, regularEval_eq, biproduct.lift_π_assoc, Category.assoc, ε_η, Category.comp_id]

@[reassoc] theorem ι_toRegular_eval (f : G → k) (g : G) :
    a.ι (A) f ≫ a.toRegular ≫ regularEval C g = f g • 𝟙 (𝟙_ C) := by
  rw [a.toRegular_eval]
  exact a.pair (A) f (LinearMap.proj g)

@[reassoc] theorem ι_toRegular (g : G) :
    a.ι (A) (B g) ≫ a.toRegular = regularDelta C g := by
  classical
  apply biproduct.hom_ext
  intro h
  apply (cancel_mono (η (act C h))).mp
  rw [Category.assoc, Category.assoc, Category.assoc, ← regularEval_eq, a.ι_toRegular_eval]
  by_cases e : g = h
  · subst h
    simp [Pi.basisFun_apply]
  · rw [regularDelta_eval_ne C e]
    simp [Pi.basisFun_apply, Ne.symm e]

/-- Reassemble a function by its delta columns. -/
def fromRegular : (R).X.obj ⟶ (K.obj (A)).1.obj :=
  biproduct.desc fun g => η (act C g) ≫ a.ι (A) (B g)

@[reassoc] theorem regularDelta_fromRegular (g : G) :
    regularDelta C g ≫ a.fromRegular = a.ι (A) (B g) := by
  rw [regularDelta_eq, fromRegular, Category.assoc, biproduct.ι_desc, ε_η_assoc]

include a in
/-- Delta columns are a jointly epimorphic family for `K(kᴳ)`. -/
theorem delta_ext {Y : C} {f p : (K.obj (A)).1.obj ⟶ Y}
    (h : ∀ g : G, a.ι (A) (B g) ≫ f = a.ι (A) (B g) ≫ p) : f = p := by
  apply a.hom_ext (A)
  change ∀ v : G → k, a.ι (A) v ≫ f = a.ι (A) v ≫ p
  intro v
  rw [← (B).sum_repr v, map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  simp only [map_smul, Linear.smul_comp, h]

/-- The linear coordinate isomorphism `K(kᴳ) ≅ Ind(𝟙)`. -/
def regularBaseIso : (K.obj (A)).1.obj ≅ (R).X.obj where
  hom := a.toRegular
  inv := a.fromRegular
  hom_inv_id := by
    apply a.delta_ext
    intro g
    rw [a.ι_toRegular_assoc, a.regularDelta_fromRegular, Category.comp_id]
  inv_hom_id := by
    apply biproduct.hom_ext'
    intro g
    apply (cancel_epi (ε (act C g))).mp
    rw [← Category.assoc, ← regularDelta_eq, a.regularDelta_fromRegular_assoc,
      a.ι_toRegular]
    erw [Category.comp_id, regularDelta_eq]

/-- The comparison intertwines the given left regular action with induction. -/
theorem toRegular_fixed (g : G) : translate g (K.obj (A)).1 (R).X a.toRegular = a.toRegular := by
  apply a.delta_ext
  intro h
  let j := g⁻¹ * h
  have t : a.ι (A) (B h) = translate g (I) (K.obj (A)).1 (a.ι (A) (B j)) := by
    rw [a.action]
    change _ = a.ι (A) (TannakaDuality.FiniteGroup.leftRegular g (B j))
    rw [leftRegular_basis, show g * j = h by simp [j]]
  rw [a.ι_toRegular, t, ← translate_comp g (I) (K.obj (A)).1 (R).X, a.ι_toRegular, translate_regularDelta]
  simp [j]

/-- The left regular function representation in `Cᴳ` is `Ind(𝟙)`. -/
def regularIso : (K.obj (A)).1 ≅ (R).X :=
  isoMk a.regularBaseIso (fun g => (invariant_iff g _ _ _).mp (a.toRegular_fixed g))


end CatLib.EquivariantObject.RepFrame
