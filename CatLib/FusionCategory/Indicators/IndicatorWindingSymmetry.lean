/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:58:29 +08:00
-/
module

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

/-- Any natural power of rotation has the same trace on isomorphic central inputs. -/
theorem trace_centralRotation_pow_iso {Z W : Center C} (e : Z ≅ W) (T : C) (n l : ℕ) :
    LinearMap.trace ℂ _ ((centralRotationUnit p r ht T Z n).val ^ l) =
      LinearMap.trace ℂ _ ((centralRotationUnit p r ht T W n).val ^ l) := by
  let R := centralRotationUnit p r ht T Z n
  let R' := centralRotationUnit p r ht T W n
  let E := Linear.homCongr ℂ ((Center.forget C).mapIso e) (Iso.refl (tensorPowerObject T (n+1)))
  have move (f) : R'.val (E f) = E (R.val f) := by
    dsimp only [R,R']; rw [centralRotationUnit_val,centralRotationUnit_val]
    let H := powerCut T 1 n (n+1) (by omega)
    let L := powerCut T n 1 (n+1) (by omega)
    let X := tensorPowerObject T 1
    let Y := tensorPowerObject T n
    change centralRotate W p X Y ((((e.inv.f ≫ f) ≫ 𝟙 _) ≫ H.inv)) ≫ L.hom =
      (e.inv.f ≫ (centralRotate Z p X Y (f ≫ H.inv) ≫ L.hom)) ≫ 𝟙 _
    simp only [Category.comp_id,Category.assoc,centralRotate,centralRotateWith_precomp]
  have eq : E.conjAlgEquiv ℂ R.val = R'.val := by
    ext x
    change E (R.val (E.symm x)) = R'.val x
    rw [← move,E.apply_symm_apply]
  change LinearMap.trace ℂ _ (R.val^l) = LinearMap.trace ℂ _ (R'.val^l)
  have power : (E.conjAlgEquiv ℂ) (R.val^l) = R'.val^l :=
    (map_pow (E.conjAlgEquiv ℂ) R.val l).trans (congrArg (· ^ l) eq)
  exact (LinearMap.trace_conj' (R.val^l) E).symm.trans (congrArg (LinearMap.trace ℂ _) power)

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Complex conjugation reverses any winding number on a central simple. -/
theorem indicator_conj_winding (i : SimpleClass (Center C)) (V : C) (m : ℕ) (l : ℤ) :
    conj (generalizedIndicator p r ht i V m l) = generalizedIndicator p r ht i V m (-l) := by
  let R := generalizedRotationUnit p r ht i V m
  let N := orderOf (twistScalar ℂ r i)
  have npos : 0<N := (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i)).orderOf_pos
  let M := (m+1)*N
  have pos : 0<M := Nat.mul_pos (Nat.succ_pos _) npos
  let : NeZero M := ⟨pos.ne'⟩
  let ζ := Complex.exp (2*Real.pi*Complex.I/M)
  have prim : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp _ pos.ne'
  have full : R^M=1 := generalizedRotationUnit_pow_period p r ht i V m (pow_orderOf_eq_one _)
  let U := R^l
  have per : U^M=1 := by
    change (R^l)^M=1
    rw [← zpow_natCast (R^l),← zpow_mul,mul_comm,zpow_mul,zpow_natCast,full,one_zpow]
  have pred : M-1+1=M := Nat.sub_add_cancel pos
  have ζinv : conj ζ=ζ^(M-1) := by
    rw [←Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one prim.pow_eq_one pos.ne')]
    apply inv_eq_of_mul_eq_one_right
    rw [←pow_succ',pred,prim.pow_eq_one]
  have power := galois_finite_order_trace_pow U.val
    (show U.val^M=1 from by simpa using congrArg Units.val per) prim
    (Complex.conjAe.restrictScalars ℚ) (M-1) 1 ζinv
  change conj (LinearMap.trace ℂ _ (U.val ^ 1)) = LinearMap.trace ℂ _ (U.val ^ (1*(M-1))) at power
  have inv : U^(M-1)=U⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,pred,per]
  simp only [pow_one,one_mul,←Units.val_pow_eq_pow_val,inv] at power
  simpa only [generalizedIndicator,zpow_neg] using power

end CatLib.FusionCenter
