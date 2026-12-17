/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:37:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.FiberGauge
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # Normalizing a quasi-fiber functor (EGNO Exercise 5.12.3)

Each unitor diagram defines a natural automorphism of the underlying functor.
The two automorphisms agree on the unit. Applying their inverses to the two
inputs of the tensor comparison and adjusting the unit by their common value
gives a normalized quasi-fiber structure on the same functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiFiberStructure
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe w
variable {k : Type w} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] {F : C ⥤ ModuleCat.{w} k} (J : QuasiFiberStructure k F)

/-- The discrepancy in the left unitor diagram. -/
def leftDefect : F ≅ F :=
  NatIso.ofComponents (fun X => (λ_ (F.obj X)).symm ≪≫ whiskerRightIso J.unitIso (F.obj X) ≪≫
    J.tensorIso.app (𝟙_ C, X) ≪≫ F.mapIso (λ_ X)) (by
      intro X Y f
      have h : (F.map (𝟙 (𝟙_ C)) ⊗ₘ F.map f) ≫ (J.tensorIso.app (𝟙_ C, Y)).hom =
          (J.tensorIso.app (𝟙_ C, X)).hom ≫ F.map (𝟙 (𝟙_ C) ⊗ₘ f) :=
        J.tensorIso.hom.naturality (Prod.mkHom (𝟙 (𝟙_ C)) f)
      rw [F.map_id, id_tensorHom, id_tensorHom] at h
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Functor.mapIso_hom,
        Category.assoc]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ← Category.assoc
        (F.obj (𝟙_ C) ◁ F.map f), h, Category.assoc, ← F.map_comp, leftUnitor_naturality,
        F.map_comp])

/-- The discrepancy in the right unitor diagram. -/
def rightDefect : F ≅ F :=
  NatIso.ofComponents (fun X => (ρ_ (F.obj X)).symm ≪≫ whiskerLeftIso (F.obj X) J.unitIso ≪≫
    J.tensorIso.app (X, 𝟙_ C) ≪≫ F.mapIso (ρ_ X)) (by
      intro X Y f
      have h : (F.map f ⊗ₘ F.map (𝟙 (𝟙_ C))) ≫ (J.tensorIso.app (Y, 𝟙_ C)).hom =
          (J.tensorIso.app (X, 𝟙_ C)).hom ≫ F.map (f ⊗ₘ 𝟙 (𝟙_ C)) :=
        J.tensorIso.hom.naturality (Prod.mkHom f (𝟙 (𝟙_ C)))
      rw [F.map_id, tensorHom_id, tensorHom_id] at h
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
        Category.assoc]
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← Category.assoc
        (F.map f ▷ F.obj (𝟙_ C)), h, Category.assoc, ← F.map_comp, rightUnitor_naturality,
        F.map_comp])

/-- The two discrepancies agree on the unit by equality of the two unitors there. -/
theorem defects_unit : J.leftDefect.app (𝟙_ C) = J.rightDefect.app (𝟙_ C) := by
  apply Iso.ext
  apply (cancel_epi J.unitIso.hom).mp
  change J.unitIso.hom ≫ (λ_ (F.obj (𝟙_ C))).inv ≫ J.unitIso.hom ▷ F.obj (𝟙_ C) ≫
    (J.tensorIso.app (𝟙_ C, 𝟙_ C)).hom ≫ F.map (λ_ (𝟙_ C)).hom =
    J.unitIso.hom ≫ (ρ_ (F.obj (𝟙_ C))).inv ≫ F.obj (𝟙_ C) ◁ J.unitIso.hom ≫
    (J.tensorIso.app (𝟙_ C, 𝟙_ C)).hom ≫ F.map (ρ_ (𝟙_ C)).hom
  rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    unitors_inv_equal, unitors_equal, whisker_exchange_assoc]

/-- Normalize the tensor comparison while retaining the underlying functor. -/
def normalized : QuasiFiberStructure k F where
  base := J.base
  unitIso := J.unitIso ≪≫ J.leftDefect.app (𝟙_ C)
  tensorIso := Functor.isoWhiskerRight (NatIso.prod J.rightDefect.symm J.leftDefect.symm)
    (tensor (ModuleCat k)) ≪≫ J.tensorIso

theorem normalized_isNormalized : J.normalized.IsNormalized := by
  constructor
  · intro X
    change (J.unitIso.hom ≫ (J.leftDefect.app (𝟙_ C)).hom) ▷ F.obj X ≫
      ((J.rightDefect.app (𝟙_ C)).inv ⊗ₘ (J.leftDefect.app X).inv) ≫
      (J.tensorIso.app (𝟙_ C, X)).hom ≫ F.map (λ_ X).hom = (λ_ (F.obj X)).hom
    have h : J.unitIso.hom ▷ F.obj X ≫ (J.tensorIso.app (𝟙_ C, X)).hom ≫ F.map (λ_ X).hom =
        (λ_ (F.obj X)).hom ≫ (J.leftDefect.app X).hom := by
      simp [leftDefect]
    rw [J.defects_unit, whiskerRight_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, tensorHom_def'_assoc, h, leftUnitor_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id]
  · intro X
    change F.obj X ◁ (J.unitIso.hom ≫ (J.leftDefect.app (𝟙_ C)).hom) ≫
      ((J.rightDefect.app X).inv ⊗ₘ (J.leftDefect.app (𝟙_ C)).inv) ≫
      (J.tensorIso.app (X, 𝟙_ C)).hom ≫ F.map (ρ_ X).hom = (ρ_ (F.obj X)).hom
    have h : F.obj X ◁ J.unitIso.hom ≫ (J.tensorIso.app (X, 𝟙_ C)).hom ≫ F.map (ρ_ X).hom =
        (ρ_ (F.obj X)).hom ≫ (J.rightDefect.app X).hom := by
      simp [rightDefect]
    rw [whiskerLeft_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, tensorHom_def_assoc, h, rightUnitor_naturality_assoc, Iso.inv_hom_id,
      Category.comp_id]

/-- Exercise 5.12.3. The normalized tensor comparison differs from the
original comparison by the twist of Definition 5.12.2. -/
theorem exists_normalized :
    ∃ K : QuasiFiberStructure k F, K.IsNormalized ∧
      (J.twist K).hom ≫ J.tensorIso.hom = K.tensorIso.hom :=
  ⟨J.normalized, J.normalized_isNormalized, J.twist_comp J.normalized⟩

end CatLib.QuasiFiberStructure
