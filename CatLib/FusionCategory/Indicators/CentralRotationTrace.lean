/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/FrobeniusSchur/GenAdditive.lean.
-/
module

public import CatLib.CategoryTheory.Semisimple.PrecompositionTrace
public import CatLib.CategoryTheory.Semisimple.SimpleRepresentatives
public import CatLib.FusionCategory.Indicators.ZeroDegree
public import CatLib.FusionCategory.Indicators.GeneralizedField
public import CatLib.TensorCategory.SplitSimple

/-! # Winding traces at arbitrary central inputs

Naturality under precomposition makes the trace additive in the central
variable. The same proof applies to a positive-degree rotation and to the
vacuum loop, including their reversed orientations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory GrothendieckRing
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "L" => SimpleClass (Center C)

/-- The multiplicity trace of a family natural in the central source. -/
theorem trace_forget_eq_sum (V : C) (T : ∀ Z : Center C, Module.End ℂ (Z.1 ⟶ V))
    (nat : ∀ {A B : Center C} (u : A ⟶ B) (f : B.1 ⟶ V), T A (u.f ≫ f) = u.f ≫ T B f)
    (Z : Center C) : LinearMap.trace ℂ _ (T Z) =
      ∑ i : L, (Module.finrank ℂ (i.rep ⟶ Z) : ℂ) * LinearMap.trace ℂ _ (T i.rep) := by
  have := HasSchurDecomposition.ofAbelian (IsMultifusionCategory.semisimple (C := Center C) ℂ)
  obtain ⟨E⟩ := SimpleClass.nonempty_decomposition Z
  have : (Center.forget C).Additive := ⟨fun {X Y} {f g} => rfl⟩
  exact E.trace_precomp_eq_sum SimpleClass.homOrthogonal_out
    (fun _ f => by obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id ℂ f; exact ⟨a, ha.symm⟩)
    SimpleClass.id_out_ne_zero (Center.forget C) V T (fun u f => nat u f)

variable (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- Precomposition by a central morphism commutes with one turn. -/
theorem centralRotationUnit_precomp {A B : Center C} (u : A ⟶ B) (V : C) (m : ℕ)
    (f : B.1 ⟶ tensorPowerObject V (m+1)) :
    (centralRotationUnit p r ht V A m).val (u.f ≫ f) =
      u.f ≫ (centralRotationUnit p r ht V B m).val f := by
  rw [centralRotationUnit_val, centralRotationUnit_val]
  let H := powerCut V 1 m (m+1) (by omega)
  let K := powerCut V m 1 (m+1) (by omega)
  let X := tensorPowerObject V 1
  let Y := tensorPowerObject V m
  change centralRotate A p X Y ((u.f ≫ f) ≫ H.inv) ≫ K.hom =
    u.f ≫ centralRotate B p X Y (f ≫ H.inv) ≫ K.hom
  simp only [Category.assoc, centralRotate, centralRotateWith_precomp]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- Naturality for arbitrary integer winding, including inverse powers. -/
theorem centralRotationUnit_zpow_precomp {A B : Center C} (u : A ⟶ B) (V : C) (m : ℕ)
    (l : ℤ) (f : B.1 ⟶ tensorPowerObject V (m+1)) :
    (centralRotationUnit p r ht V A m ^ l).val (u.f ≫ f) =
      u.f ≫ (centralRotationUnit p r ht V B m ^ l).val f := by
  let R (Z : Center C) := centralRotationUnit p r ht V Z m
  have h (g : B.1 ⟶ tensorPowerObject V (m+1)) :
      (R A).inv (u.f ≫ g) = u.f ≫ (R B).inv g := by
    have e := centralRotationUnit_precomp p r ht u V m ((R B).inv g)
    change (R A).val _ = u.f ≫ ((R B).val * (R B).inv) g at e
    rw [Units.val_inv, Module.End.one_apply] at e
    rw [← e]
    change ((R A).inv * (R A).val) _ = _
    rw [Units.inv_val, Module.End.one_apply]
  induction l using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n:ℤ) 1, zpow_add, zpow_add, zpow_one, zpow_one]
    simp only [Units.val_mul, Module.End.mul_apply, ih, centralRotationUnit_precomp]
  | pred n ih =>
    rw [show -(n:ℤ) - 1 = -1 + -(n:ℤ) by ring, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one]
    simp only [Units.val_mul, Module.End.mul_apply, ih]
    exact h _

/-- Trace on the entire central input, without choosing a splitting. -/
def centralWindingTrace (Z : Center C) (V : C) (m : ℕ) (l : ℤ) : ℂ :=
  LinearMap.trace ℂ _ (centralRotationUnit p r ht V Z m ^ l).val

theorem centralWindingTrace_eq_sum (Z : Center C) (V : C) (m : ℕ) (l : ℤ) :
    centralWindingTrace p r ht Z V m l =
      ∑ i : L, (Module.finrank ℂ (i.rep ⟶ Z) : ℂ) * generalizedIndicator p r ht i V m l :=
  trace_forget_eq_sum (tensorPowerObject V (m+1)) (fun B => (centralRotationUnit p r ht V B m ^ l).val)
    (fun u f => centralRotationUnit_zpow_precomp p r ht u V m l f) Z

variable [Fintype (SimpleClass C)]

theorem loopTrace_eq_sum (Z : Center C) (V : C) :
    loopTrace p Z V =
      ∑ i : L, (Module.finrank ℂ (i.rep ⟶ Z) : ℂ) * loopTrace p i.rep V := by
  refine trace_forget_eq_sum (𝟙_ C) (fun B => functionalAction p B (of V)) ?_ Z
  intro A B u f
  rw [functionalAction_of, functionalAction_of, transfer_precomp]

end CatLib.FusionCenter
