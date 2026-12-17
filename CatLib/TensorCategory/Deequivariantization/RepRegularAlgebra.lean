/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:58:29 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RepRegularIso

/-!
# The canonical identification of regular algebras

The image of `kᴳ` in `Cᴳ` coincides with `Ind(𝟙)` as a central algebra.
The isomorphism preserves the right translations. Both the pointwise
multiplication and its compatibility with left translations are recovered
by testing maps on vector columns.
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

local notation "L" => K ⋙ Center.forget (E)
local notation "M" => Functor.obj (Functor.mapMon (L)) (functionAlgebra k G)
local notation "D" => inductionπ G (𝟙_ C)


@[reassoc] theorem ι_toRegular_counit (f : G → k) :
    a.ι (A) f ≫ a.toRegular ≫ (D) = f 1 • 𝟙 (𝟙_ C) := by
  have h := a.ι_toRegular_eval f 1
  rw [regularEval, translate_one] at h
  exact h

/-- The comparison carries the constant function `1` to the unit of `Ind(𝟙)`. -/
theorem regularIso_one :
    MonObj.one (X := (M).X) ≫ a.regularIso.hom = MonObj.one (X := (R).X) := by
  apply regular_ext C
  rw [comp_hom, Category.assoc, regular_one_counit]
  change ((𝟙 _ ≫ (ε K).f.hom) ≫ (K.map (constant k G)).f.hom) ≫ a.toRegular ≫ (D) = _
  rw [Category.id_comp, ← a.unit, a.naturality]
  exact (a.ι_toRegular_counit (fun _ => 1)).trans (one_smul k _)

/-- The equivariant algebra comparison preserves all right translations. -/
theorem regularIso_translate (g : G) :
    (K.map (FiniteGroupRepresentations.translate k G g)).f ≫ a.regularIso.hom =
      a.regularIso.hom ≫ regularTranslate C g := by
  apply regular_ext C
  rw [comp_hom, comp_hom, Category.assoc, Category.assoc, regularTranslate_counit]
  apply a.hom_ext (A)
  change ∀ f : G → k, a.ι (A) f ≫ (K.map (FiniteGroupRepresentations.translate k G g)).f.hom ≫
    a.toRegular ≫ (D) = a.ι (A) f ≫ a.toRegular ≫ regularEval C g
  intro f
  rw [← Category.assoc, a.naturality, a.ι_toRegular_eval]
  exact (a.ι_toRegular_counit (fun h => f (h * g))).trans (by rw [one_mul])

omit [Fintype G] in
/-- The tensor comparison without the initial inverse unitor. -/
@[reassoc] theorem tensor_columns (V W : FDRep k G) (v : V) (w : W) :
    (a.ι V v ⊗ₘ a.ι W w) ≫ (μ K V W).f.hom =
      (λ_ (U)).hom ≫ a.ι (V ⊗ W) (v ⊗ₜ[k] w) := by
  rw [← a.tensor, Iso.hom_inv_id_assoc]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

theorem regularIso_mul :
    MonObj.mul (X := (M).X) ≫ a.regularIso.hom =
      (a.regularIso.hom ⊗ₘ a.regularIso.hom) ≫ MonObj.mul (X := (R).X) := by
  apply regular_ext C
  rw [comp_hom, comp_hom, Category.assoc, Category.assoc, regular_mul_counit]
  change ((𝟙 _ ≫ (μ K (A) (A)).f.hom) ≫ (K.map (pointwise k G)).f.hom) ≫
    a.toRegular ≫ (D) = (a.toRegular ⊗ₘ a.toRegular) ≫ ((D) ⊗ₘ (D)) ≫ (λ_ (U)).hom
  rw [Category.id_comp, Category.assoc, ← Category.assoc _ ((D) ⊗ₘ (D)), tensorHom_comp_tensorHom]
  apply a.hom_ext_right (A) _
  intro f
  apply a.hom_ext_left (A) _
  intro h
  rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc, a.tensor_columns_assoc,
    ← Category.assoc (a.ι _ _), a.naturality, ← Category.assoc _ (_ ⊗ₘ _),
    tensorHom_comp_tensorHom]
  let x : G → k := f
  let y : G → k := h
  change (λ_ (U)).hom ≫ a.ι (A) (x * y) ≫ a.toRegular ≫ (D) =
    ((a.ι (A) x ≫ a.toRegular ≫ (D)) ⊗ₘ (a.ι (A) y ≫ a.toRegular ≫ (D))) ≫ (λ_ (U)).hom
  rw [a.ι_toRegular_counit, a.ι_toRegular_counit, a.ι_toRegular_counit]
  simp [MonoidalCategory.tensorHom_def, Linear.comp_smul, Linear.smul_comp, smul_smul, mul_comm]

/-- `K(kᴳ) ≅ Ind(𝟙)` as algebras in `Cᴳ`. -/
def regularAlgebraIso : (M) ≅ (R) :=
  Mon.mkIso a.regularIso a.regularIso_one a.regularIso_mul


variable [RigidCategory C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inverse comparison carries the unit crossing of each `δ_g` to
the identical crossing in the chosen copy of `Repₖ(G)`. -/
theorem regularIso_inv_central (Y : E) :
    a.regularIso.inv ▷ Y ≫ ((K.obj (A)).2.β Y).hom =
      ((regularCentral G C).2.β Y).hom ≫ Y ◁ a.regularIso.inv := by
  apply Hom.ext
  change (a.fromRegular ⊗ₘ 𝟙 Y.obj) ≫ ((K.obj (A)).2.β Y).hom.hom =
    ((regularCentral G C).2.β Y).hom.hom ≫ (𝟙 Y.obj ⊗ₘ a.fromRegular)
  rw [tensorHom_id, id_tensorHom]
  apply regularDelta_ext C Y.obj
  intro g
  rw [← comp_whiskerRight_assoc, a.regularDelta_fromRegular, a.central,
    regularDelta_crossing_assoc, ← whiskerLeft_comp, a.regularDelta_fromRegular]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `K(kᴳ) ≅ Ind(𝟙)` preserves the half-braiding against every `Y ∈ Cᴳ`. -/
theorem regularIso_central (Y : E) :
    ((K.obj (A)).2.β Y).hom ≫ Y ◁ a.regularIso.hom =
      a.regularIso.hom ▷ Y ≫ ((regularCentral G C).2.β Y).hom := by
  apply (cancel_epi (a.regularIso.inv ▷ Y)).mp
  rw [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← Category.assoc, a.regularIso_inv_central, Category.assoc, ← whiskerLeft_comp,
    Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]


end CatLib.EquivariantObject.RepFrame
