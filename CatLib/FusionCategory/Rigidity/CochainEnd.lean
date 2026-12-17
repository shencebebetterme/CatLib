/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:47:10 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.DavydovYetter

/-!
# The central end and natural cochains of a tensor functor

For `F : C ⥤ D` the object underlying `A = F(I(𝟙))` represents families
`P ⊗ F(X) ⟶ F(X)` natural in `X`. We identify the representing maps
explicitly with the relative half-braiding followed by the counit. This
identification is independent of the choice of left adjoint to `F`.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and
relative homological algebra*, §4.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory FusionCenter RelativeCenter
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal

set_option backward.isDefEq.respectTransparency false

section Transport

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [RightRigidCategory C] {G : D ⥤ C} {F : C ⥤ D}
    [F.Monoidal] (a : G ⊣ F) (P : D)

theorem tensorHom_naturality {X Y : C} (f : X ⟶ Y)
    (u : G.obj P ⊗ X ⟶ X) (v : G.obj P ⊗ Y ⟶ Y) :
    G.obj P ◁ f ≫ v = u ≫ f ↔
      P ◁ F.map f ≫ tensorHomEquiv a P Y Y v = tensorHomEquiv a P X X u ≫ F.map f := by
  rw [← (tensorHomEquiv a P X Y).injective.eq_iff]
  simp only [tensorHomEquiv_apply, Functor.map_comp, Category.assoc]
  rw [whisker_exchange_assoc, ← μ_natural_right_assoc]
  rfl

/-- Adjunction with the projection formula simultaneously in all variables. -/
def tensorHomNatEquiv : (tensorLeft (G.obj P) ⟶ 𝟭 C) ≃ (F ⋙ tensorLeft P ⟶ F) where
  toFun u := {
    app X := tensorHomEquiv a P X X (u.app X)
    naturality := fun _ _ f => (tensorHom_naturality a P f _ _).mp (u.naturality f) }
  invFun v := {
    app X := (tensorHomEquiv a P X X).symm (v.app X)
    naturality := by
      intro X Y f
      apply (tensorHom_naturality a P f _ _).mpr
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact v.naturality f }
  left_inv u := by ext X; exact Equiv.symm_apply_apply _ _
  right_inv v := by ext X; exact Equiv.apply_symm_apply _ _

end Transport

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MonoidalCategory D]

local notation "I" => FusionCategory.centralInduction k C
local notation "adj" => FusionCategory.centralInductionAdjunction k C

/-- The actual right adjoint of central forgetting represents natural families
`P ⊗ X ⟶ X ⊗ V`. -/
def inductionFamilies (P V : C) :
    (P ⟶ ((I).obj V).1) ≃ (tensorLeft P ⟶ tensorRight V) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := inductionComparison_isIso k (adj) V
  exact ((Iso.refl P).homCongr (asIso (inductionComparison k (adj) V))).trans
    (inductionEndEquiv k P V)

theorem inductionFamilies_app {P V : C} (f : P ⟶ ((I).obj V).1) (X : C) :
    (inductionFamilies k P V f).app X =
      f ▷ X ≫ (((I).obj V).2.β X).hom ≫ X ◁ (adj).counit.app V := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  simp only [inductionFamilies, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, asIso_hom, inductionEndEquiv_app, inductionComparison,
    comp_whiskerRight, Category.assoc, endLift_evaluation]

variable (F : C ⥤ D) [F.Monoidal]

/-- The evaluation at `X` of the relative coinduced unit. -/
def evaluate (X : C) : (coinducedUnit k F).1 ⊗ F.obj X ⟶ F.obj X :=
  ((coinducedUnit k F).2.β X).hom ≫ F.obj X ◁ projection k F ≫ (ρ_ (F.obj X)).hom

/-- A chosen adjunction gives a universal family on every parameter object `P`. -/
def endEquivOfAdjunction {G : D ⥤ C} (a : G ⊣ F) (P : D) :
    (P ⟶ (coinducedUnit k F).1) ≃ (F ⋙ tensorLeft P ⟶ F) :=
  (a.homEquiv P ((I).obj (𝟙_ C)).1).symm.trans <|
    (inductionFamilies k _ _).trans <|
      ((Iso.refl _).homCongr (show tensorRight (𝟙_ C) ≅ 𝟭 C from
        NatIso.ofComponents (fun X => ρ_ X) (fun f => rightUnitor_naturality f))).trans
        (tensorHomNatEquiv a P)

theorem endEquivOfAdjunction_app {G : D ⥤ C} (a : G ⊣ F) {P : D}
    (f : P ⟶ (coinducedUnit k F).1) (X : C) :
    (endEquivOfAdjunction k F a P f).app X = f ▷ F.obj X ≫ evaluate k F X := by
  let Z := (I).obj (𝟙_ C)
  let g := (a.homEquiv P Z.1).symm f
  simp only [endEquivOfAdjunction, Equiv.trans_apply, tensorHomNatEquiv, Equiv.coe_fn_mk,
    Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, NatTrans.comp_app, inductionFamilies_app,
    tensorHomEquiv_apply]
  change a.unit.app P ▷ F.obj X ≫ μ F _ X ≫ F.map
    ((g ▷ X ≫ (Z.2.β X).hom ≫ X ◁ (adj).counit.app (𝟙_ C)) ≫ (ρ_ X).hom) =
    f ▷ F.obj X ≫ (RelativeHalfBraiding.mapCrossing F (Z.2.β X)).hom ≫
      F.obj X ◁ projection k F ≫ (ρ_ _).hom
  have e : a.unit.app P ≫ F.map g = f := (a.homEquiv P Z.1).apply_symm_apply f
  rw [RelativeHalfBraiding.mapCrossing_hom, projection, whiskerLeft_comp]
  simp only [F.map_comp, Category.assoc, map_rightUnitor]
  rw [← μ_natural_left_assoc, ← comp_whiskerRight_assoc, e, δ_natural_right_assoc]
  rfl

variable [Preadditive D] [Linear k D] [F.Additive] [F.Linear k]
  [∀ X Y : D, Module.Finite k (X ⟶ Y)]

/-- Universality of `F(I(𝟙))` for natural families `P ⊗ FX ⟶ FX`. -/
def cochainEndEquiv (P : D) :
    (P ⟶ (coinducedUnit k F).1) ≃ (F ⋙ tensorLeft P ⟶ F) := by
  let := Semisimple.isRightAdjoint k F (IsMultifusionCategory.semisimple (k := k))
  exact endEquivOfAdjunction k F (Adjunction.ofIsRightAdjoint F) P

theorem cochainEndEquiv_app {P : D} (f : P ⟶ (coinducedUnit k F).1) (X : C) :
    (cochainEndEquiv k F P f).app X = f ▷ F.obj X ≫ evaluate k F X := by
  let := Semisimple.isRightAdjoint k F (IsMultifusionCategory.semisimple (k := k))
  exact endEquivOfAdjunction_app k F (Adjunction.ofIsRightAdjoint F) f X

/-- The ordinary first cochains of `F` are the global elements of the relative end. -/
def firstCochainEquiv : (𝟙_ D ⟶ (coinducedUnit k F).1) ≃ (F ⟶ F) :=
  (cochainEndEquiv k F (𝟙_ D)).trans
    ((show F ⋙ tensorLeft (𝟙_ D) ≅ F from
      NatIso.ofComponents (fun X => λ_ (F.obj X)) (fun f => leftUnitor_naturality (F.map f))).homCongr
        (Iso.refl _))

end CatLib.DavydovYetter
