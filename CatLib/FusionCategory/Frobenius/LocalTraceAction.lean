/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:30:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalTraceOrbit

/-! # The restricted action and its right tensor module functors

The acting category is a monoidal full subcategory of the diagonal
block. Its unit is the chosen support U, which need not be the ambient
unit. The action unit constraint therefore includes U into the unit
before applying the ambient left unitor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalTrace
open CategoryTheory MonoidalCategory MonoidalLeftAction FusionCenter BlockMorita
open scoped MonoidalLeftAction
attribute [local instance] blockFusion
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] {u : Retract U (𝟙_ A)}
    {D : ObjectProperty (Block u u)} [D.IsMonoidal]
    {P Q : ObjectProperty A} {X Y : A}

/-- Support and closure needed to restrict the action of the diagonal. -/
structure Stable (D : ObjectProperty (Block u u)) (P : ObjectProperty A) : Prop where
  row (W : A) : P W → IsIso (u.i ▷ W)
  act (Z : Block u u) (W : A) : D Z → P W → P (Z.obj ⊗ W)

variable (p : Stable D P) (q : Stable D Q)

@[instance_reducible] def action (p : Stable D P) :
    MonoidalLeftAction D.FullSubcategory P.FullSubcategory where
  actionObj Z W := ⟨Z.obj.obj ⊗ W.obj, p.act _ _ Z.property W.property⟩
  actionHomLeft f W := P.homMk (f.hom.hom ▷ W.obj)
  actionHomRight Z {_ _} f := P.homMk (Z.obj.obj ◁ f.hom)
  actionHom f g := P.homMk (f.hom.hom ⊗ₘ g.hom)
  actionAssocIso Z T W := P.isoMk (α_ Z.obj.obj T.obj.obj W.obj)
  actionUnitIso W := by
    let := p.row W.obj W.property
    exact P.isoMk (asIso (u.i ▷ W.obj) ≪≫ λ_ W.obj)
  actionHom_def f g := P.hom_ext (tensorHom_def f.hom.hom g.hom)
  actionHomRight_id Z W := P.hom_ext (whiskerLeft_id Z.obj.obj W.obj)
  id_actionHomLeft Z W := P.hom_ext (id_whiskerRight Z.obj.obj W.obj)
  actionHom_comp f g a b := P.hom_ext (tensorHom_comp_tensorHom f.hom.hom a.hom g.hom.hom b.hom).symm
  actionAssocIso_hom_naturality f g a :=
    P.hom_ext (associator_naturality f.hom.hom g.hom.hom a.hom)
  actionUnitIso_hom_naturality {K L} f := by
    apply P.hom_ext
    change (u.i ▷ K.obj ≫ (λ_ K.obj).hom) ≫ f.hom =
      U ◁ f.hom ≫ u.i ▷ L.obj ≫ (λ_ L.obj).hom
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
  whiskerLeft_actionHomLeft Z {_ _} f W :=
    P.hom_ext (MonoidalLeftAction.whiskerLeft_actionHomLeft Z.obj.obj f.hom.hom W.obj)
  whiskerRight_actionHomLeft Z f W :=
    P.hom_ext (MonoidalLeftAction.whiskerRight_actionHomLeft Z.obj.obj f.hom.hom W.obj)
  associator_actionHom X Y Z W := P.hom_ext (pentagon X.obj.obj Y.obj.obj Z.obj.obj W.obj)
  leftUnitor_actionHom Z W := by
    apply P.hom_ext
    change (u.i ▷ Z.obj.obj ≫ (λ_ Z.obj.obj).hom) ▷ W.obj =
      (α_ U Z.obj.obj W.obj).hom ≫ u.i ▷ (Z.obj.obj ⊗ W.obj) ≫ (λ_ _).hom
    simp
  rightUnitor_actionHom Z W := by
    apply P.hom_ext
    change (Z.obj.obj ◁ u.i ≫ (ρ_ Z.obj.obj).hom) ▷ W.obj =
      (α_ Z.obj.obj U W.obj).hom ≫ Z.obj.obj ◁ (u.i ▷ W.obj ≫ (λ_ W.obj).hom)
    rw [whiskerLeft_comp, ← associator_naturality_middle_assoc, triangle, comp_whiskerRight]

/-- Tensoring on the right commutes with the restricted module action. -/
def moduleTensor (p : Stable D P) (q : Stable D Q) (h : ∀ W, P W → Q (W ⊗ X)) :
    letI := action p
    letI := action q
    ModuleFunctor D.FullSubcategory P.FullSubcategory Q.FullSubcategory := by
  letI := action p
  letI := action q
  letI : (tensor h).LaxLeftLinear D.FullSubcategory := {
    μₗ Z W := Q.homMk (α_ Z.obj.obj W.obj X).inv
    μₗ_naturality_left {Z T} f W := by
      apply Q.hom_ext
      change f.hom.hom ▷ (W.obj ⊗ X) ≫ (α_ T.obj.obj W.obj X).inv =
        (α_ Z.obj.obj W.obj X).inv ≫ f.hom.hom ▷ W.obj ▷ X
      simp
    μₗ_naturality_right Z {W K} f := by
      apply Q.hom_ext
      change Z.obj.obj ◁ (f.hom ▷ X) ≫ (α_ Z.obj.obj K.obj X).inv =
        (α_ Z.obj.obj W.obj X).inv ≫ (Z.obj.obj ◁ f.hom) ▷ X
      simp
    μₗ_associativity Z T W := by
      apply Q.hom_ext
      change (α_ (Z.obj.obj ⊗ T.obj.obj) W.obj X).inv ≫ (α_ Z.obj.obj T.obj.obj W.obj).hom ▷ X =
        (α_ Z.obj.obj T.obj.obj (W.obj ⊗ X)).hom ≫ Z.obj.obj ◁ (α_ T.obj.obj W.obj X).inv ≫
          (α_ Z.obj.obj (T.obj.obj ⊗ W.obj) X).inv
      monoidal
    μₗ_unitality W := by
      apply Q.hom_ext
      change u.i ▷ (W.obj ⊗ X) ≫ (λ_ _).hom =
        (α_ U W.obj X).inv ≫ (u.i ▷ W.obj ≫ (λ_ _).hom) ▷ X
      simp }
  letI (Z : D.FullSubcategory) (W : P.FullSubcategory) :
      IsIso (Functor.LaxLeftLinear.μₗ (tensor h) Z W) := by
    let : IsIso (Q.ι.map (Functor.LaxLeftLinear.μₗ (tensor h) Z W)) := (α_ Z.obj.obj W.obj X).isIso_inv
    exact isIso_of_reflects_iso _ Q.ι
  exact { toFunctor := tensor h, linear := ModuleInternalHom.leftLinearOfIsIso _ }

end CatLib.Frobenius.LocalTrace
