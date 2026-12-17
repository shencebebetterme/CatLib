/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:20:50 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RecoveryTensor
public import Mathlib.CategoryTheory.HomCongr

/-!
# Translating the coinduced object

For the forgetful functor `U : Cᴳ ⥤ C` and its right adjoint `I`, the
comparison `I X ≅ I (T g X)` is the mate of the isomorphism `U ≅ T g U`.
It moves the coordinate at `h*g` to that at `h`. Multiplication and tensor
compatibility follow by transposing to the counit of `U ⊣ I`.

See EGNO, *Tensor Categories*, §§2.7, 4.15 and 8.23.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {G : Type*} [Group G] [Finite G] (C : Type*) [Category* C] [CategoricalGroupAction G C]
  [Abelian C]

local notation "I" => induction G C
local notation "E" => EquivariantObject G C
local notation "a" => coinductionAdjunction G C

/-- Two equivariant maps into `I X` coincide when their identity coordinates agree. -/
theorem coinduction_ext {Z : E} {X : C} {p q : Z ⟶ (I).obj X}
    (e : p.hom ≫ (a).counit.app X = q.hom ≫ (a).counit.app X) : p = q :=
  ((a).homEquiv Z X).symm.injective e

@[reassoc] theorem induction_map_counit {X Y : C} (f : X ⟶ Y) :
    ((I).map f).hom ≫ (a).counit.app Y = (a).counit.app X ≫ f :=
  (a).counit.naturality f

/-- Translation on maps `U Z ⟶ X` with only the domain equivariant. -/
def translateOut (g : G) (Z : E) (X : C) : (Z.obj ⟶ X) ≃ (Z.obj ⟶ (act C g).obj X) :=
  ((Functor.FullyFaithful.ofFullyFaithful (act C g)).homEquiv).trans
    (Iso.homCongr (Z.u g) (Iso.refl _))

omit [Finite G] [Abelian C] in
theorem translateOut_apply (g : G) (Z : E) {X : C} (p : Z.obj ⟶ X) :
    translateOut C g Z X p = (Z.u g).inv ≫ (act C g).map p := by
  change (Z.u g).inv ≫ (act C g).map p ≫ 𝟙 _ = _
  rw [Category.comp_id]

/-- The map `I X ⟶ I (T g X)` whose identity coordinate is the translate of `ε_X`. -/
def inductionShift (g : G) (X : C) : (I).obj X ⟶ (I).obj ((act C g).obj X) :=
  (a).homEquiv _ _ (translateOut C g ((I).obj X) X ((a).counit.app X))

@[reassoc] theorem inductionShift_counit (g : G) (X : C) :
    (inductionShift C g X).hom ≫ (a).counit.app ((act C g).obj X) =
      (((I).obj X).u g).inv ≫ (act C g).map ((a).counit.app X) := by
  exact (((a).homEquiv _ _).symm_apply_apply _).trans (translateOut_apply C g _ _)

/-- Under the adjunction, postcomposition with `inductionShift` is `translateOut`. -/
theorem inductionShift_transpose (g : G) {Z : E} {X : C} (p : Z ⟶ (I).obj X) :
    ((a).homEquiv _ _).symm (p ≫ inductionShift C g X) =
      translateOut C g Z X (((a).homEquiv _ _).symm p) := by
  rw [coinduction_homEquiv_symm, coinduction_homEquiv_symm, translateOut_apply, comp_hom,
    Category.assoc, inductionShift_counit, Functor.map_comp]
  apply (cancel_epi (Z.u g).hom).mp
  rw [p.comm_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

instance inductionShift_isIso (g : G) (X : C) : IsIso (inductionShift C g X) := by
  apply isIso_of_yoneda_map_bijective
  intro Z
  let e := ((a).homEquiv Z X).symm.trans ((translateOut C g Z X).trans ((a).homEquiv Z _))
  have h : (fun p : Z ⟶ (I).obj X => p ≫ inductionShift C g X) = e := by
    funext p
    exact ((a).homEquiv _ _).symm_apply_eq.mp (inductionShift_transpose C g p)
  rw [h]
  exact e.bijective

@[reassoc] theorem inductionShift_naturality (g : G) {X Y : C} (f : X ⟶ Y) :
    (I).map f ≫ inductionShift C g Y = inductionShift C g X ≫ (I).map ((act C g).map f) := by
  apply ((a).homEquiv _ _).symm.injective
  rw [inductionShift_transpose, translateOut_apply, coinduction_homEquiv_symm, induction_map_counit,
    coinduction_homEquiv_symm, comp_hom, Category.assoc, induction_map_counit,
    ← Category.assoc, inductionShift_counit, Category.assoc, Functor.map_comp]

/-- At the identity the shift is inverse to `I(T 1 X) ⟶ I X`. -/
@[reassoc] theorem inductionShift_one (X : C) :
    inductionShift C (1 : G) X ≫ (I).map ((oneIso G C).hom.app X) = 𝟙 _ := by
  apply coinduction_ext
  rw [comp_hom, Category.assoc, induction_map_counit, ← Category.assoc, inductionShift_counit,
    Category.assoc, id_hom]
  erw [(oneIso G C).hom.naturality ((a).counit.app X), ← u_one ((I).obj X), Iso.inv_hom_id_assoc,
    Category.id_comp]
  rfl

/-- Shifting by `h` and then by `g` agrees with shifting by `g*h` via the action comparison. -/
@[reassoc] theorem inductionShift_mul (g h : G) (X : C) :
    inductionShift C h X ≫ inductionShift C g ((act C h).obj X) ≫
      (I).map ((mulIso C g h).hom.app X) = inductionShift C (g*h) X := by
  apply coinduction_ext
  rw [← Category.assoc, comp_hom, Category.assoc, induction_map_counit, ← Category.assoc,
    ← coinduction_homEquiv_symm, inductionShift_transpose, translateOut_apply,
    coinduction_homEquiv_symm, inductionShift_counit, inductionShift_counit]
  let Z := (I).obj X
  apply (cancel_epi ((act C g).map (Z.u h).hom ≫ (Z.u g).hom)).mp
  conv_rhs => rw [Z.mul, Category.assoc, Iso.hom_inv_id_assoc]
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_assoc]
  exact (mulIso C g h).hom.naturality _

variable [MonoidalCategory C] [MonoidalGroupAction G C]

omit [Finite G] [Abelian C] in
/-- Translation commutes with the tensor product on maps out of equivariant objects. -/
theorem translateOut_tensor (g : G) (Z W : E) {X Y : C} (p : Z.obj ⟶ X) (q : W.obj ⟶ Y) :
    translateOut C g (Z ⊗ W) (X ⊗ Y) (p ⊗ₘ q) =
      (translateOut C g Z X p ⊗ₘ translateOut C g W Y q) ≫ μ (act C g) X Y := by
  rw [translateOut_apply, translateOut_apply, translateOut_apply]
  change (((Z.u g).inv ⊗ₘ (W.u g).inv) ≫ μ (act C g) Z.obj W.obj) ≫ _ = _
  erw [Category.assoc, ← μ_natural (act C g) p q, ← Category.assoc, tensorHom_comp_tensorHom]

/-- The adjoint tensorator `I X ⊗ I Y ⟶ I (X ⊗ Y)` intertwines the shifts. -/
@[reassoc] theorem inductionShift_tensor (g : G) (X Y : C) :
    inductionTensorator G C X Y ≫ inductionShift C g (X ⊗ Y) =
      (inductionShift C g X ⊗ₘ inductionShift C g Y) ≫
        inductionTensorator G C ((act C g).obj X) ((act C g).obj Y) ≫
          (I).map (μ (act C g) X Y) := by
  apply ((a).homEquiv _ _).symm.injective
  rw [inductionShift_transpose, coinduction_homEquiv_symm, inductionTensorator_counit,
    translateOut_tensor C g ((I).obj X) ((I).obj Y), translateOut_apply, translateOut_apply,
    coinduction_homEquiv_symm, comp_hom, comp_hom, Category.assoc, Category.assoc,
    induction_map_counit, ← Category.assoc (inductionTensorator _ _ _ _).hom,
    inductionTensorator_counit]
  change _ = ((inductionShift C g X).hom ⊗ₘ (inductionShift C g Y).hom) ≫ _ ≫ _
  rw [← Category.assoc, tensorHom_comp_tensorHom, inductionShift_counit, inductionShift_counit]

end CatLib.EquivariantObject
