/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SecondIndicatorTrace

/-! # Iterated twists on the induction end

Each inverse twist moves one dual strand into the argument of the universal
family. At all orders, the cut trace only probes the tensor-unit summand of
the corresponding tensor power of the dual.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.FusionCenter
namespace CatLib
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Append n right tensor factors to S, retaining the associators implicit
in the successive end evaluations. -/
def appendTensor (T : C) : ℕ → C → C
  | 0, S => S
  | n+1, S => appendTensor T n (S ⊗ T)

variable [RigidCategory C]

/-- The n successive partial evaluations that close n inverse twists. -/
def iterateEndRotation (p : PivotalStructure C) {A V : C} :
    (n : ℕ) → (S : C) →
      (A ⊗ appendTensor (Vᘁ : C) n S ⟶ appendTensor (Vᘁ : C) n S ⊗ V) →
      (A ⊗ S ⟶ S ⊗ V)
  | 0, _, f => f
  | n+1, S, f => rotateEndValue p S (iterateEndRotation p n (S ⊗ (Vᘁ : C)) f)

variable (k : Type*) [Field k] [IsAlgClosed k] [Abelian C] [Linear k C]
  [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

/-- The universal family of the inverse n-th twist on the induced object,
in terms of the unmodified end family at the iterated dual product. -/
theorem induction_inverseTwist_power_family (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) {A V : C} (f : A ⟶ inductionEnd V) (n : ℕ) (S : C) :
    let Z := centralInductionObj k V
    (inductionEndEquiv k A V (f ≫ ((End.of (t.θ.inv.app Z) ^ n).asHom).f)).app S =
      iterateEndRotation p n S ((inductionEndEquiv k A V f).app (appendTensor (Vᘁ : C) n S)) := by
  intro Z
  induction n generalizing S with
  | zero =>
    change (inductionEndEquiv k A V (f ≫ 𝟙 (inductionEnd V))).app S = _
    rw [Category.comp_id]
    rfl
  | succ n ih =>
    let u := (End.of (t.θ.inv.app Z) ^ n).asHom
    have power : (End.of (t.θ.inv.app Z) ^ (n+1)).asHom = u ≫ t.θ.inv.app Z := by
      rw [pow_succ']; rfl
    rw [power, Center.comp_f, ← Category.assoc, induction_inverseTwist_family k p t ht, ih]
    rfl

/-- Closing an arbitrary input coefficient against an inverse twist power
evaluates its universal family on the corresponding tensor power of V*. -/
theorem inverseTwist_power_coefficient (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) (V : C) (s : V ⟶ inductionEnd V) (n : ℕ) :
    let Z := centralInductionObj k V
    let T := (Vᘁ : C)
    let u := (End.of (t.θ.inv.app Z) ^ (n+1)).asHom
    (leftQuantumTrace ((s ≫ u.f ≫ endCounit k V) ≫ p.iso.hom.app V)).asHom =
      η_ V T ≫ iterateEndRotation p n T ((inductionEndEquiv k V V s).app (appendTensor T n T)) ≫ ε_ V T := by
  intro Z T u
  let a := (End.of (t.θ.inv.app Z) ^ n).asHom
  have power : u = a ≫ t.θ.inv.app Z := by dsimp only [u]; rw [pow_succ']; rfl
  have h : (t.θ.inv.app Z).f ≫ p.iso.hom.app Z.1 = centerDrinfeld Z := by
    erw [← ht Z, ← Category.assoc, ← Center.comp_f, Iso.inv_hom_id_app, Center.id_f, Category.id_comp]
  have natural : endCounit k V ≫ p.iso.hom.app V = p.iso.hom.app Z.1 ≫ (doubleDual C).map (endCounit k V) :=
    p.iso.hom.naturality _
  have eq : (s ≫ u.f ≫ endCounit k V) ≫ p.iso.hom.app V =
      (s ≫ a.f) ≫ centerDrinfeld Z ≫ (doubleDual C).map (endCounit k V) := by
    rw [power, Center.comp_f, Category.assoc, Category.assoc, natural, Category.assoc, ← Category.assoc (t.θ.inv.app Z).f,
      h, Category.assoc]
  change (leftQuantumTrace ((s ≫ u.f ≫ endCounit k V) ≫ p.iso.hom.app V)).asHom = _
  rw [eq, endCounit_trace_block, induction_inverseTwist_power_family k p t ht s n]

/-- Closing the unit coefficient of the inverse (n+1)-st twist reduces
to the unit-supported family on (V*) raised to the (n+1)-st power. -/
theorem inverseTwist_power_unitCut (p : PivotalStructure C) (t : BraidingTwist (Center C))
    (ht : CenterTwistInducedBy p t) (V : C) (n : ℕ) :
    let Z := centralInductionObj k V
    let T := (Vᘁ : C)
    let u := (End.of (t.θ.inv.app Z) ^ (n+1)).asHom
    (leftQuantumTrace ((FusionCenter.endCounitSection k V ≫ u.f ≫ endCounit k V) ≫ p.iso.hom.app V)).asHom =
      η_ V T ≫ iterateEndRotation p n T ((FusionCenter.unitFamily k V).app (appendTensor T n T)) ≫ ε_ V T := by
  simpa only [FusionCenter.endCounitSection,Equiv.apply_symm_apply] using
    inverseTwist_power_coefficient k p t ht V (FusionCenter.endCounitSection k V) n

end CatLib
