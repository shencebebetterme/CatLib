/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:58:29 +08:00
-/
module
public import CatLib.CategoryTheory.Semisimple.PrecompositionTrace

public import CatLib.FusionCategory.Indicators.GeneralizedGaloisTrace
public import CatLib.FusionCategory.Indicators.GeneralizedWindingTrace

/-! # Conjugation and isomorphism invariance of winding traces -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [RigidCategory (Center C)]
    (p : PivotalStructure C) (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)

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

/-- Integer winding has the same trace on isomorphic central inputs. -/
theorem trace_centralRotation_zpow_iso {Z W : Center C} (e : Z ≅ W) (T : C) (n : ℕ) (l : ℤ) :
    LinearMap.trace ℂ _ (centralRotationUnit p r ht T Z n ^ l).val =
      LinearMap.trace ℂ _ (centralRotationUnit p r ht T W n ^ l).val :=
  Linear.trace_precomp_iso ((Center.forget C).mapIso e)
    (centralRotationUnit p r ht T Z n ^ l).val (centralRotationUnit p r ht T W n ^ l).val
    (centralRotationUnit_zpow_precomp p r ht e.inv T n l)

/-- Natural powers are the nonnegative windings. -/
theorem trace_centralRotation_pow_iso {Z W : Center C} (e : Z ≅ W) (T : C) (n l : ℕ) :
    LinearMap.trace ℂ _ ((centralRotationUnit p r ht T Z n).val ^ l) =
      LinearMap.trace ℂ _ ((centralRotationUnit p r ht T W n).val ^ l) := by
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val] using
    trace_centralRotation_zpow_iso p r ht e T n l

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Complex conjugation reverses any winding number on a central simple. -/
theorem indicator_conj_winding (i : SimpleClass (Center C)) (V : C) (m : ℕ) (l : ℤ) :
    conj (generalizedIndicator p r ht i V m l) = generalizedIndicator p r ht i V m (-l) := by
  let N := orderOf (twistScalar ℂ r i)
  have npos : 0 < N := (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i)).orderOf_pos
  have : NeZero N := ⟨npos.ne'⟩
  exact generalizedIndicator_conj p r ht i V m l (N := N) (pow_orderOf_eq_one _)

end CatLib.FusionCenter
