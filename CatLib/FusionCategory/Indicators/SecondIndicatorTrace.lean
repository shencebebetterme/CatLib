/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionTrace
public import CatLib.FusionCategory.Center.InductionProjection
public import CatLib.FusionCategory.Center.FormalCodegreeTransfer
public import CatLib.FusionCategory.Center.CounitSection

/-! # Rotation of the universal family under the central twist

Cutting an inverse twist at the inducing object adds its right dual to the
argument of the end family. Two rotations evaluate the family on the
tensor square of that dual. This is the local calculation in the
second Frobenius–Schur indicator formula.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

section Pivotal
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- Cutting an inverse central twist at any underlying map gives the
half-braiding with the dual of the target followed by ordinary evaluation. -/
theorem inverseTwist_cap (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) (Z : Center C) {V : C} (g : Z.1 ⟶ V) :
    ((t.θ.inv.app Z).f ≫ g) ▷ (Vᘁ : C) ≫ pivotalCap p V =
      (Z.2.β (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ g ≫ ε_ V (Vᘁ : C) := by
  have u : (t.θ.inv.app Z).f ≫ p.iso.hom.app Z.1 = centerDrinfeld Z := by
    erw [← ht Z, ← Category.assoc, ← Center.comp_f, Iso.inv_hom_id_app, Center.id_f, Category.id_comp]
  have eq : ((t.θ.inv.app Z).f ≫ g) ≫ p.iso.hom.app V = centerDrinfeld Z ≫ (doubleDual C).map g := by
    have hn : g ≫ p.iso.hom.app V = p.iso.hom.app Z.1 ≫ (doubleDual C).map g := p.iso.hom.naturality g
    rw [Category.assoc, hn, ← Category.assoc, u]
  rw [pivotalCap, ← Category.assoc, ← comp_whiskerRight, eq]
  change (centerDrinfeld Z ≫ (gᘁ)ᘁ) ▷ (Vᘁ : C) ≫ _ = _
  simp only [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation]
  rw [← whisker_exchange_assoc (centerDrinfeld Z) (gᘁ), centerDrinfeld_evaluation,
    Z.2.naturality_assoc, rightAdjointMate_comp_evaluation]
end Pivotal

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- An inverse twist moves one copy of the input dual into the argument
of the universal end family. The statement is written in uncurried form. -/
theorem induction_inverseTwist_rotation (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) {A V : C} (f : A ⟶ inductionEnd V) (S : C) :
    let T := (Vᘁ : C)
    let Z := centralInductionObj k V
    ((inductionEndEquiv k A V (f ≫ (t.θ.inv.app Z).f)).app S) ▷ T ≫ (α_ S V T).hom ≫
        S ◁ pivotalCap p V =
      (α_ A S T).hom ≫ (inductionEndEquiv k A V f).app (S ⊗ T) ≫
        (α_ S T V).hom ≫ S ◁ ε_ V T := by
  intro T Z
  let g := endCounit k V
  let u : Z ⟶ Z := t.θ.inv.app Z
  let ev := endEvaluation k V
  have hb (X : C) : (Z.2.β X).hom ≫ X ◁ g = ev.app X :=
    crossing_endCounit k Z.2 (endCrossing_evaluation k V) X
  have family : (inductionEndEquiv k A V (f ≫ u.f)).app S =
      f ▷ S ≫ (Z.2.β S).hom ≫ S ◁ (u.f ≫ g) := by
    rw [inductionEndEquiv_app, ← hb, comp_whiskerRight, Category.assoc,
      ← Category.assoc (u.f ▷ S), u.comm, Category.assoc, whiskerLeft_comp]
  rw [family]
  calc
    _ = (f ▷ S ≫ (Z.2.β S).hom) ▷ T ≫ (α_ S Z.1 T).hom ≫ S ◁ ((u.f ≫ g) ▷ T ≫ pivotalCap p V) := by monoidal
    _ = (f ▷ S ≫ (Z.2.β S).hom) ▷ T ≫ (α_ S Z.1 T).hom ≫ S ◁ (ev.app T ≫ ε_ V T) := by
      have cap : (u.f ≫ g) ▷ T ≫ pivotalCap p V = ev.app T ≫ ε_ V T := by
        rw [show (u.f ≫ g) ▷ T ≫ pivotalCap p V = _ from inverseTwist_cap p t ht Z g,
          ← hb T, Category.assoc]
      rw [cap]
    _ = (α_ A S T).hom ≫ f ▷ (S ⊗ T) ≫ ev.app (S ⊗ T) ≫ (α_ S T V).hom ≫ S ◁ ε_ V T := by
      have he := endCrossing_evaluation k V S T
      change (Z.2.β S).hom ▷ T ≫ (α_ S Z.1 T).hom ≫ S ◁ ev.app T =
        (α_ Z.1 S T).hom ≫ ev.app (S ⊗ T) ≫ (α_ S T V).hom at he
      calc
        _ = (f ▷ S) ▷ T ≫ ((Z.2.β S).hom ▷ T ≫ (α_ S Z.1 T).hom ≫ S ◁ ev.app T) ≫ S ◁ ε_ V T := by monoidal
        _ = _ := by rw [he]; monoidal
    _ = _ := by rw [inductionEndEquiv_app, Category.assoc]

/-- Close the last dual strand and use the pivot to return to V. -/
def rotateEndValue (p : PivotalStructure C) {A V : C} (S : C)
    (a : A ⊗ (S ⊗ (Vᘁ : C)) ⟶ (S ⊗ (Vᘁ : C)) ⊗ V) : A ⊗ S ⟶ S ⊗ V :=
  tensorRightHomEquiv (A ⊗ S) (Vᘁ) ((Vᘁ : C)ᘁ : C) S
    ((α_ A S (Vᘁ : C)).hom ≫ a ≫ (α_ S (Vᘁ : C) V).hom ≫ S ◁ ε_ V (Vᘁ) ≫ (ρ_ S).hom) ≫
    S ◁ p.iso.inv.app V

theorem induction_inverseTwist_family (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) {A V : C} (f : A ⟶ inductionEnd V) (S : C) :
    (inductionEndEquiv k A V (f ≫ (t.θ.inv.app (centralInductionObj k V)).f)).app S =
      rotateEndValue p S ((inductionEndEquiv k A V f).app (S ⊗ (Vᘁ : C))) := by
  let T := (Vᘁ : C)
  let Z := centralInductionObj k V
  let g : A ⊗ S ⟶ S ⊗ V := (inductionEndEquiv k A V (f ≫ (t.θ.inv.app Z).f)).app S
  let F := (inductionEndEquiv k A V f).app (S ⊗ T)
  let e := tensorRightHomEquiv (A ⊗ S) T (Tᘁ : C) S
  have un : e.symm (g ≫ S ◁ p.iso.hom.app V) =
      (α_ A S T).hom ≫ F ≫ (α_ S T V).hom ≫ S ◁ ε_ V T ≫ (ρ_ S).hom := by
    calc
      _ = (g ▷ T ≫ (α_ S V T).hom ≫ S ◁ pivotalCap p V) ≫ (ρ_ S).hom := by
        change (g ≫ S ◁ p.iso.hom.app V) ▷ T ≫ (α_ S (Tᘁ : C) T).hom ≫ S ◁ ε_ T (Tᘁ : C) ≫
          (ρ_ S).hom = _
        dsimp only [pivotalCap, T]
        monoidal
      _ = _ := by rw [show g ▷ T ≫ (α_ S V T).hom ≫ S ◁ pivotalCap p V = _ from
          induction_inverseTwist_rotation k p t ht f S]; simp [F, T]
  have hu := congrArg e un
  rw [Equiv.apply_symm_apply] at hu
  change g = e _ ≫ S ◁ p.iso.inv.app V
  rw [← hu, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id_app]
  change g = g ≫ S ◁ 𝟙 V
  simp

/-- The squared inverse twist cut at the unit summand reduces to the
unit-supported natural family evaluated on the tensor square of V*. -/
theorem inverseTwistSquare_unitCut (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) (V : C) :
    let i := FusionCenter.endCounitSection k V
    let u := (t.θ.inv.app (centralInductionObj k V)).f
    let T := (Vᘁ : C)
    (leftQuantumTrace ((i ≫ u ≫ u ≫ endCounit k V) ≫ p.iso.hom.app V)).asHom =
      η_ V T ≫ rotateEndValue p T ((FusionCenter.unitFamily k V).app (T ⊗ T)) ≫ ε_ V T := by
  intro i u T
  let Z := centralInductionObj k V
  have h : u ≫ p.iso.hom.app Z.1 = centerDrinfeld Z := by
    dsimp only [u]
    erw [← ht Z, ← Category.assoc, ← Center.comp_f, Iso.inv_hom_id_app, Center.id_f, Category.id_comp]
  have natural : endCounit k V ≫ p.iso.hom.app V = p.iso.hom.app Z.1 ≫ (doubleDual C).map (endCounit k V) :=
    p.iso.hom.naturality _
  have eq : (i ≫ u ≫ u ≫ endCounit k V) ≫ p.iso.hom.app V =
      (i ≫ u) ≫ centerDrinfeld Z ≫ (doubleDual C).map (endCounit k V) := by
    rw [Category.assoc, Category.assoc, Category.assoc, natural, ← Category.assoc u _ ((doubleDual C).map _), h,
      Category.assoc]
  rw [eq, endCounit_trace_block, induction_inverseTwist_family k p t ht i]
  simp only [i, T, FusionCenter.endCounitSection, Equiv.apply_symm_apply]

end CatLib
