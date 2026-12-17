/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:03:07 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeHalfBraiding
public import CatLib.TensorCategory.Center.RelativeRigidUnit

/-! # The universal lift to the relative center

A map to V extends to a natural family using the half-braiding on
its source. Its lift to the induction end respects all crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeEnd

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [MonoidalCategory D] {P : ObjectProperty D} [P.IsMonoidal]

variable {V : D} (p : Presentation P V)
local notation "C" => P.FullSubcategory

/-- The family corresponding to a morphism of underlying objects. -/
def family (Z : RelativeCenter P.ι) (f : Z.1 ⟶ V) :
    P.ι ⋙ tensorLeft Z.1 ⟶ P.ι ⋙ tensorRight V where
  app T := (Z.2.β T).hom ≫ T.obj ◁ f
  naturality T U a := by
    change (Z.1 ◁ P.ι.map a) ≫ (Z.2.β U).hom ≫ P.ι.obj U ◁ f =
      ((Z.2.β T).hom ≫ P.ι.obj T ◁ f) ≫ (P.ι.map a ▷ V)
    rw [← Category.assoc, Z.2.naturality, Category.assoc, Category.assoc, whisker_exchange]

/-- Evaluation at the tensor unit. -/
def counit : p.obj ⟶ V := (ρ_ _).inv ≫ p.ev.app (𝟙_ C) ≫ (λ_ V).hom

/-- The unique lift to the underlying object of the induction end. -/
def lift (Z : RelativeCenter P.ι) (f : Z.1 ⟶ V) : Z.1 ⟶ p.obj :=
  (homEquiv p Z.1).symm (family Z f)

theorem lift_eval (Z : RelativeCenter P.ι) (f : Z.1 ⟶ V) (T : P.FullSubcategory) :
    lift p Z f ▷ T.obj ≫ p.ev.app T = (Z.2.β T).hom ≫ T.obj ◁ f := by
  rw [← homEquiv_app]
  exact congrArg (fun a => NatTrans.app a T) ((homEquiv p Z.1).apply_symm_apply (family Z f))

theorem lift_counit (Z : RelativeCenter P.ι) (f : Z.1 ⟶ V) :
    lift p Z f ≫ counit p = f := by
  have h := Z.2.unit
  change (Z.2.β (𝟙_ C)).hom ≫ 𝟙 (𝟙_ D) ▷ Z.1 =
    Z.1 ◁ 𝟙 (𝟙_ D) ≫ (ρ_ Z.1).hom ≫ (λ_ Z.1).inv at h
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp] at h
  erw [Category.comp_id] at h
  rw [counit, rightUnitor_inv_naturality_assoc, ← Category.assoc (lift p Z f ▷ 𝟙_ D)]
  erw [lift_eval p Z f (𝟙_ C), h]
  change (ρ_ Z.1).inv ≫ (((ρ_ Z.1).hom ≫ (λ_ Z.1).inv) ≫ (𝟙_ D) ◁ f) ≫ (λ_ V).hom = _
  simp

theorem lift_natural {Z W : RelativeCenter P.ι} (a : W ⟶ Z) (f : Z.1 ⟶ V) :
    lift p W (a.f ≫ f) = a.f ≫ lift p Z f := by
  apply (homEquiv p _).injective
  ext T
  rw [homEquiv_app, homEquiv_app, lift_eval, comp_whiskerRight, Category.assoc, lift_eval]
  exact (by rw [whiskerLeft_comp]; exact (a.comm_assoc T _).symm)

variable [RigidCategory D] (d : ∀ T : P.FullSubcategory, P (ᘁT.obj))

theorem lift_comm (Z : RelativeCenter P.ι) (f : Z.1 ⟶ V) (T : P.FullSubcategory) :
    lift p Z f ▷ T.obj ≫ (crossing p d T).hom = (Z.2.β T).hom ≫ T.obj ◁ lift p Z f := by
  apply ext_tensor p
  intro U
  let g := lift p Z f
  calc
    _ = (α_ Z.1 T.obj U.obj).hom ≫ (g ▷ (T.obj ⊗ U.obj) ≫ p.ev.app (T ⊗ U)) ≫
        (α_ T.obj U.obj V).hom := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [crossing_eval]
      monoidal
    _ = ((Z.2.β T).hom ▷ U.obj) ≫ (α_ T.obj Z.1 U.obj).hom ≫
        T.obj ◁ ((Z.2.β U).hom ≫ U.obj ◁ f) := by
      erw [lift_eval p Z f (T ⊗ U), RelativeCenter.inclusion_hexagon]
      monoidal
    _ = _ := by rw [← lift_eval p Z f U]; monoidal

/-- Evaluation at any test object is recovered by crossing it past the
end and evaluating at the tensor unit. -/
theorem crossing_counit (T : P.FullSubcategory) :
    (crossing p d T).hom ≫ T.obj ◁ counit p = p.ev.app T := by
  have hn : p.obj ◁ (ρ_ T.obj).inv ≫ p.ev.app (T ⊗ 𝟙_ C) = p.ev.app T ≫ (ρ_ T.obj).inv ▷ V :=
    p.ev.naturality (ρ_ T).inv
  unfold counit
  calc
    _ = (ρ_ (p.obj ⊗ T.obj)).inv ≫ ((crossing p d T).hom ▷ (𝟙_ D) ≫
        (α_ T.obj p.obj (𝟙_ D)).hom ≫ T.obj ◁ p.ev.app (𝟙_ C)) ≫ T.obj ◁ (λ_ V).hom := by monoidal
    _ = (p.obj ◁ (ρ_ T.obj).inv ≫ p.ev.app (T ⊗ 𝟙_ C)) ≫ (ρ_ T.obj).hom ▷ V := by
      erw [crossing_eval p d T (𝟙_ C)]
      monoidal
    _ = _ := by rw [hn]; simp

end CatLib.RelativeEnd
