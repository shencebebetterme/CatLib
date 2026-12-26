/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Recognition
/-
The monoidal opposite of a separable tensor category is separable.
-/
public import CatLib.TensorCategory.Module.Dual.MonoidalOppositeCat
public import CatLib.TensorCategory.Equivalence.Tensor
public import CatLib.TensorCategory.Separable

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The monoidal opposite of a separable tensor category

The monoidal opposite `Cᴹᵒᵖ` of a monoidal category `C` has the same objects and morphisms and
the tensor product in the other order. An object of the Drinfeld centre of `Cᴹᵒᵖ` is an object
`z` of `C` with isomorphisms `u ⊗ z ≅ z ⊗ u`: the inverses of a half-braiding of `z` in `C`.
So the two centres are equivalent categories, and `Cᴹᵒᵖ` is a multifusion category with
semisimple centre exactly when `C` is.

* `CatLib.TensorCategory.Center.mopEquivalence C`: the equivalence between the Drinfeld centre of
  `C` and that of `Cᴹᵒᵖ`, which inverts the half-braidings.
* `CatLib.TensorCategory.monoidalPreadditive_mop`, `CatLib.TensorCategory.monoidalLinear_mop`,
  `CatLib.TensorCategory.nonempty_rigidCategory_mop`: the tensor product of `Cᴹᵒᵖ` is bilinear, and `Cᴹᵒᵖ`
  is rigid, when this holds in `C`.
* `CatLib.AdmitsMultitensor.mop`, `CatLib.AdmitsMultifusion.mop`: the monoidal opposite of a
  multitensor, respectively multifusion, category is one.
* `CatLib.TensorCategory.IsSeparable.mop`: the monoidal opposite of a separable tensor category is
  separable.
* `CatLib.TensorCategory.FinTensorCat.isSeparable_mop`: the same for the monoidal opposite
  `CatLib.TensorCategory.FinTensorCat.mop` of a finite tensor category.

Except in the last statement, the additive and linear structures of `Cᴹᵒᵖ` are arbitrary ones
for which the functor `unmopFunctor C : Cᴹᵒᵖ ⥤ C` is additive and linear.
-/

noncomputable section

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalOpposite

universe w v u

namespace Center
open CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A half-braiding `z ⊗ u ≅ u ⊗ z` of an object `z` of `C` gives a half-braiding of `z` in the
monoidal opposite of `C`, where the tensor product of `z` and `u` is `u ⊗ z`: its inverse. -/
def mopHalfBraiding (X : Center C) : HalfBraiding (mop X.1) where
  β U := (X.2.β (unmop U)).symm.mop
  monoidal U U' := by
    apply MonoidalOpposite.hom_ext
    simp only [Iso.mop, Functor.mapIso_hom, Iso.symm_hom, mopFunctor_map, Quiver.Hom.unmop_mop,
      unmop_tensorObj, unmop_comp, unmop_inv_associator, unmop_whiskerRight,
      unmop_hom_associator, unmop_whiskerLeft]
    rw [← cancel_epi (X.2.β _).hom, Iso.hom_inv_id, HalfBraiding.monoidal]
    simp
  naturality {U U'} f := by
    apply MonoidalOpposite.hom_ext
    simp only [Iso.mop, Functor.mapIso_hom, Iso.symm_hom, mopFunctor_map, Quiver.Hom.unmop_mop,
      unmop_comp, unmop_whiskerLeft, unmop_whiskerRight]
    rw [← cancel_epi (X.2.β _).hom, Iso.hom_inv_id_assoc,
      ← HalfBraiding.naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- A half-braiding of an object of the monoidal opposite of `C` gives a half-braiding of the
same object in `C`: its inverse. -/
def unmopHalfBraiding (Y : Center Cᴹᵒᵖ) :
    HalfBraiding (unmop Y.1) where
  β U := (Y.2.β (mop U)).symm.unmop
  monoidal U U' := by
    apply Quiver.Hom.mop_inj
    simp only [Iso.unmop, Functor.mapIso_hom, Iso.symm_hom, unmopFunctor_map,
      Quiver.Hom.mop_unmop, mop_comp, mop_inv_associator, mop_whiskerRight,
      mop_hom_associator, mop_whiskerLeft, mop_tensorObj]
    rw [← cancel_epi (Y.2.β _).hom, Iso.hom_inv_id, HalfBraiding.monoidal]
    simp
  naturality {U U'} f := by
    apply Quiver.Hom.mop_inj
    simp only [Iso.unmop, Functor.mapIso_hom, Iso.symm_hom, unmopFunctor_map,
      Quiver.Hom.mop_unmop, mop_comp, mop_whiskerLeft, mop_whiskerRight]
    rw [← cancel_epi (Y.2.β _).hom, Iso.hom_inv_id_assoc,
      ← HalfBraiding.naturality_assoc, Iso.hom_inv_id, Category.comp_id]

variable (C) in
/-- The functor from the Drinfeld centre of `C` to the Drinfeld centre of the monoidal opposite
of `C`: the same objects and morphisms, with the inverse half-braidings. -/
def toMop : Center C ⥤ Center Cᴹᵒᵖ where
  obj X := Sigma.mk (mop X.1) (mopHalfBraiding X)
  map {X Y} f := Center.Hom.mk (f.f).mop (fun U => by
    apply MonoidalOpposite.hom_ext
    change unmop U ◁ f.f ≫ (Y.2.β (unmop U)).inv =
      (X.2.β (unmop U)).inv ≫ f.f ▷ unmop U
    rw [← cancel_epi (X.2.β (unmop U)).hom, Iso.hom_inv_id_assoc,
      ← Center.Hom.comm_assoc, Iso.hom_inv_id, Category.comp_id])
  map_id X := Center.Hom.ext (by simp)
  map_comp f g := Center.Hom.ext (by simp)

variable (C) in
/-- The functor from the Drinfeld centre of the monoidal opposite of `C` to the Drinfeld centre
of `C`: the same objects and morphisms, with the inverse half-braidings. -/
def ofMop : Center Cᴹᵒᵖ ⥤ Center C where
  obj Y := Sigma.mk (unmop Y.1) (unmopHalfBraiding Y)
  map {X Y} f := Center.Hom.mk (f.f).unmop (fun U => by
    apply Quiver.Hom.mop_inj
    change mop U ◁ f.f ≫ (Y.2.β (mop U)).inv =
      (X.2.β (mop U)).inv ≫ f.f ▷ mop U
    rw [← cancel_epi (X.2.β (mop U)).hom, Iso.hom_inv_id_assoc,
      ← Center.Hom.comm_assoc, Iso.hom_inv_id, Category.comp_id])
  map_id X := Center.Hom.ext (by simp)
  map_comp f g := Center.Hom.ext (by simp)

/-- An object of the Drinfeld centre of `C` is its image under the functor to the centre of the
monoidal opposite and back: the isomorphism is the identity of the underlying object. -/
def toMopOfMopIso (X : Center C) : X ≅ (ofMop C).obj ((toMop C).obj X) :=
  letI φ : X ⟶ (ofMop C).obj ((toMop C).obj X) := ⟨𝟙 X.1, fun U => by
    change 𝟙 X.1 ▷ U ≫ (X.2.β U).hom =
      (X.2.β U).hom ≫ U ◁ 𝟙 X.1
    rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]⟩
  haveI : IsIso ((Center.forget C).map φ) := by
    change IsIso (𝟙 X.1)
    infer_instance
  haveI : IsIso φ := isIso_of_reflects_iso φ (Center.forget C)
  asIso φ

/-- An object of the Drinfeld centre of the monoidal opposite of `C` is its image under the
functor to the centre of `C` and back: the isomorphism is the identity of the underlying
object. -/
def ofMopToMopIso (Y : Center Cᴹᵒᵖ) : (toMop C).obj ((ofMop C).obj Y) ≅ Y :=
  letI φ : (toMop C).obj ((ofMop C).obj Y) ⟶ Y := ⟨𝟙 Y.1, fun U => by
    change 𝟙 Y.1 ▷ U ≫ (Y.2.β U).hom =
      (Y.2.β U).hom ≫ U ◁ 𝟙 Y.1
    rw [id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id]⟩
  haveI : IsIso ((forget Cᴹᵒᵖ).map φ) := by
    change IsIso (𝟙 Y.1)
    infer_instance
  haveI : IsIso φ := isIso_of_reflects_iso φ (forget Cᴹᵒᵖ)
  asIso φ

variable (C) in
/-- The Drinfeld centre of a monoidal category `C` is equivalent to the Drinfeld centre of the
monoidal opposite of `C`: an object with a half-braiding goes to the same object with the
inverse half-braiding. -/
def mopEquivalence : Center C ≌ Center Cᴹᵒᵖ where
  functor := toMop C
  inverse := ofMop C
  unitIso := NatIso.ofComponents toMopOfMopIso (fun {X Y} f => (Center.forget _).map_injective (by
    change f.f ≫ 𝟙 Y.1 = 𝟙 X.1 ≫ f.f
    rw [Category.comp_id, Category.id_comp]))
  counitIso := NatIso.ofComponents ofMopToMopIso (fun {X Y} f => (Center.forget _).map_injective (by
    change f.f ≫ 𝟙 Y.1 =
      𝟙 X.1 ≫ f.f
    rw [Category.comp_id, Category.id_comp]))
  functor_unitIso_comp X := (Center.forget _).map_injective (by
    change 𝟙 (mop X.1) ≫ 𝟙 (mop X.1) =
      𝟙 (mop X.1)
    rw [Category.comp_id])

end Center

section Opposite

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [Preadditive Cᴹᵒᵖ] [(unmopFunctor C).Additive]

omit [MonoidalCategory C] in
/-- If the functor from the monoidal opposite of `C` to `C` is additive, so is the functor from
`C` to its monoidal opposite. -/
theorem mopFunctor_additive_of_unmopFunctor : (mopFunctor C).Additive where
  map_add {X Y f g} := by
    apply MonoidalOpposite.hom_ext
    exact ((unmopFunctor C).map_add (f := f.mop) (g := g.mop)).symm

/-- The tensor product of the monoidal opposite of `C` is additive in each variable when that
of `C` is. -/
theorem monoidalPreadditive_mop [MonoidalPreadditive C] : MonoidalPreadditive Cᴹᵒᵖ where
  whiskerLeft_zero {X Y Z} := by
    apply MonoidalOpposite.hom_ext
    have h0 : (0 : Y ⟶ Z).unmop = 0 := (unmopFunctor C).map_zero Y Z
    have h1 : (0 : X ⊗ Y ⟶ X ⊗ Z).unmop = 0 := (unmopFunctor C).map_zero _ _
    rw [unmop_whiskerLeft, h0, h1, MonoidalPreadditive.zero_whiskerRight]
  zero_whiskerRight {X Y Z} := by
    apply MonoidalOpposite.hom_ext
    have h0 : (0 : Y ⟶ Z).unmop = 0 := (unmopFunctor C).map_zero Y Z
    have h1 : (0 : Y ⊗ X ⟶ Z ⊗ X).unmop = 0 := (unmopFunctor C).map_zero _ _
    rw [unmop_whiskerRight, h0, h1, MonoidalPreadditive.whiskerLeft_zero]
  whiskerLeft_add {X Y Z} f g := by
    apply MonoidalOpposite.hom_ext
    have h0 : (f + g).unmop = f.unmop + g.unmop := (unmopFunctor C).map_add
    have h1 : (X ◁ f + X ◁ g).unmop = (X ◁ f).unmop + (X ◁ g).unmop :=
      (unmopFunctor C).map_add
    rw [unmop_whiskerLeft, h0, h1, MonoidalPreadditive.add_whiskerRight, unmop_whiskerLeft,
      unmop_whiskerLeft]
  add_whiskerRight {X Y Z} f g := by
    apply MonoidalOpposite.hom_ext
    have h0 : (f + g).unmop = f.unmop + g.unmop := (unmopFunctor C).map_add
    have h1 : (f ▷ X + g ▷ X).unmop = (f ▷ X).unmop + (g ▷ X).unmop :=
      (unmopFunctor C).map_add
    rw [unmop_whiskerRight, h0, h1, MonoidalPreadditive.whiskerLeft_add, unmop_whiskerRight,
      unmop_whiskerRight]

omit [Preadditive C] [Preadditive Cᴹᵒᵖ] [(unmopFunctor C).Additive] in
/-- The monoidal opposite of a rigid monoidal category is rigid: the right duals of `C` are the
left duals of its monoidal opposite, and conversely. -/
theorem nonempty_rigidCategory_mop (h : Nonempty (RigidCategory C)) :
    Nonempty (RigidCategory Cᴹᵒᵖ) := by
  obtain ⟨r⟩ := h
  exact ⟨{ toRightRigidCategory := rightRigidCategoryMop C
           toLeftRigidCategory := leftRigidCategoryMop C }⟩

variable (k : Type w) [Field k] [Linear k C] [Linear k Cᴹᵒᵖ] [(unmopFunctor C).Linear k]

omit [MonoidalCategory C] [(unmopFunctor C).Additive] in
/-- If the functor from the monoidal opposite of `C` to `C` is linear, so is the functor from
`C` to its monoidal opposite. -/
theorem mopFunctor_linear_of_unmopFunctor : (mopFunctor C).Linear k where
  map_smul {X Y} f r := by
    apply MonoidalOpposite.hom_ext
    exact ((unmopFunctor C).map_smul r f.mop).symm

omit [(unmopFunctor C).Additive] in
/-- The tensor product of the monoidal opposite of `C` is linear in each variable when that of
`C` is. -/
theorem monoidalLinear_mop [MonoidalPreadditive C] [MonoidalLinear k C]
    [MonoidalPreadditive Cᴹᵒᵖ] : MonoidalLinear k Cᴹᵒᵖ where
  whiskerLeft_smul X {Y Z} r f := by
    apply MonoidalOpposite.hom_ext
    have h0 : (r • f).unmop = r • f.unmop := (unmopFunctor C).map_smul r f
    have h1 : (r • X ◁ f).unmop = r • (X ◁ f).unmop := (unmopFunctor C).map_smul r _
    rw [unmop_whiskerLeft, h0, h1, MonoidalLinear.smul_whiskerRight, unmop_whiskerLeft]
  smul_whiskerRight r {Y Z} f X := by
    apply MonoidalOpposite.hom_ext
    have h0 : (r • f).unmop = r • f.unmop := (unmopFunctor C).map_smul r f
    have h1 : (r • f ▷ X).unmop = r • (f ▷ X).unmop := (unmopFunctor C).map_smul r _
    rw [unmop_whiskerRight, h0, h1, MonoidalLinear.whiskerLeft_smul, unmop_whiskerRight]

/-- The monoidal opposite of a multitensor category is a multitensor category. -/
theorem _root_.CatLib.AdmitsMultitensor.mop [AdmitsMultitensor k C] : AdmitsMultitensor k Cᴹᵒᵖ :=
  haveI : MonoidalPreadditive C := AdmitsMultitensor.monoidalPreadditive k
  haveI : MonoidalLinear k C := AdmitsMultitensor.monoidalLinear
  haveI : MonoidalPreadditive Cᴹᵒᵖ := monoidalPreadditive_mop
  haveI : (mopEquiv C).functor.Additive := mopFunctor_additive_of_unmopFunctor
  haveI : (mopEquiv C).functor.Linear k := mopFunctor_linear_of_unmopFunctor k
  (AdmitsLocallyFinite.of_equivalence k (mopEquiv C)).multitensor
    (nonempty_rigidCategory_mop (AdmitsMultitensor.hasDuals (k := k)))
    inferInstance (monoidalLinear_mop k)

/-- The monoidal opposite of a multifusion category is a multifusion category. -/
theorem _root_.CatLib.AdmitsMultifusion.mop [AdmitsMultifusion k C] : AdmitsMultifusion k Cᴹᵒᵖ :=
  haveI : (mopEquiv C).functor.Additive := mopFunctor_additive_of_unmopFunctor
  haveI : (mopEquiv C).functor.Linear k := mopFunctor_linear_of_unmopFunctor k
  haveI := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  haveI := AdmitsFiniteAbelian.of_equivalence k (mopEquiv C)
  (AdmitsMultitensor.mop k).multifusion (AdmitsFiniteAbelian.finite_simples (k := k))
    (HasSimpleBiproducts.of_isEquivalence (mopEquiv C).functor)

variable {k} in
/-- The monoidal opposite of a separable tensor category is separable: it is a multifusion
category over the same perfect field, and its Drinfeld centre is equivalent to the Drinfeld
centre of the category, hence semisimple. -/
theorem IsSeparable.mop (h : IsSeparable k C) : IsSeparable k Cᴹᵒᵖ := by
  obtain ⟨hk, hC, hMP, P, L, hin, hss⟩ := h
  have hMPo : MonoidalPreadditive Cᴹᵒᵖ := monoidalPreadditive_mop
  have hMLo : MonoidalLinear k Cᴹᵒᵖ :=
    haveI : MonoidalLinear k C := AdmitsMultitensor.monoidalLinear
    monoidalLinear_mop k
  obtain rfl : P = Center.instPreadditive_catLib := hin.preadditive_eq
  refine ⟨hk, AdmitsMultifusion.mop k, hMPo, Center.instPreadditive_catLib,
    Center.instLinear_catLib k, Center.isInherited k Cᴹᵒᵖ, ?_⟩
  exact HasSimpleBiproducts.of_isEquivalence (Center.mopEquivalence C).functor

end Opposite

namespace FinTensorCat

variable {k : Type w} [Field k]

/-- The monoidal opposite of a separable finite tensor category is separable. -/
theorem isSeparable_mop (C : FinTensorCat.{w, v, u} k) (h : IsSeparable k C.carrier) :
    IsSeparable k C.mop.carrier :=
  @IsSeparable.mop C.carrier _ _ _ (mopPreadditiveStructure C.carrier)
    (unmopFunctor_additive C.carrier) k _ _ (mopLinearStructure C.carrier k)
    (unmopFunctor_linear C.carrier k) h

end FinTensorCat

end CatLib.TensorCategory
