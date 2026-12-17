/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:46:32 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSupport
public import CatLib.Models.GradedVec.Twist.GradingGroup
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.InvertibleMap
public import CatLib.FusionCategory.Center.Rigid

/-! # Central projective lines in a twisted graded category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}

/-- Tensor invertibility of a central object can be checked in the base. -/
theorem FusionCenter.invertible_iff {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
    (X : Center C) : IsTensorInvertible X ↔ IsTensorInvertible X.1 := by
  refine ⟨fun t => t.map (Center.forget C),fun t => ?_⟩
  obtain ⟨e,d⟩ := t.pairing_isIso (X.1ᘁ)
  apply (isTensorInvertible_iff_pairing_isIso X (Xᘁ)).mpr
  constructor
  · let : IsIso ((Center.forget C).map (ε_ X (Xᘁ))) := e
    exact isIso_of_reflects_iso _ (Center.forget C)
  · let : IsIso ((Center.forget C).map (η_ X (Xᘁ))) := d
    exact isIso_of_reflects_iso _ (Center.forget C)

/-- A one-dimensional projective character of the centralizer at a central degree. -/
@[ext] structure CentralLine {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) where
  z : G
  c : G → kˣ
  central : ∀ x, z*x = x*z
  law : ∀ x y, c x * c y = doubleTheta ω z x y * c (x*y)

namespace CentralLine
variable {h : IsAssociatorCocycle ω} (P : CentralLine h)
local notation "L" => GradedVec.line k (CentralLine.z P)

theorem target {a b : G} {x : G} (p : a*x=x*b) : a = P.z ↔ b = P.z := by
  constructor
  · rintro rfl
    exact mul_left_cancel (p.symm.trans (P.central x))
  · rintro rfl
    exact mul_right_cancel (p.trans (P.central x).symm)

def transport {a b : G} (x : G) (p : a*x=x*b) :
    (L).obj.obj ⟨a⟩ ≃ₗ[k] (L).obj.obj ⟨b⟩ := by
  by_cases e : a = P.z
  · have e' := (P.target p).mp e
    subst a b
    exact LinearEquiv.smulOfUnit (P.c x)
  · let := line_off (k := k) (Ne.symm e)
    let := line_off (k := k) (Ne.symm (mt (P.target p).mpr e))
    exact LinearEquiv.ofSubsingleton (R := k) ((eval k a).obj (L)) ((eval k b).obj (L))

theorem transport_self (x : G) (v : (L).obj.obj ⟨P.z⟩) :
    P.transport x (P.central x) v = (P.c x : k) • v := by
  unfold transport
  rw [dite_eq_left rfl]
  rfl

def action : ConjugationAction ω (L).obj where
  transport := P.transport
  comp {a b c} x y p q v := by
    by_cases e : a = P.z
    · have f := (P.target p).mp e
      have g := (P.target q).mp f
      subst a b c
      rw [transport_self,transport_self,transport_self,smul_smul,smul_smul,
        ← Units.val_mul,← Units.val_mul,mul_comm (P.c y),P.law]
    · have t := mt (P.target q).mpr (mt (P.target p).mpr e)
      exact (line_off (k := k) (Ne.symm t)).elim _ _

local notation "V" => TwistedGradedVec ω h
local notation "Z" => Center (TwistedGradedVec ω h)

def obj : Z := ConjugationAction.centerObject (X := (L)) h P.action

theorem acts (x : G) : ActsBy (P.obj) (P.central x) (P.c x) := fun v =>
  (centralTransport_centerObject (X := (L)) P.action x (P.central x) v).trans (P.transport_self x v)

theorem invertible : IsTensorInvertible (P.obj) :=
  (FusionCenter.invertible_iff _).mpr (pointed ω h _ (inferInstanceAs (Simple (L))))

theorem flux : HasFlux (P.obj) P.z := (lineSelf k P.z).toLinearEquiv.symm.injective.nontrivial

theorem only_flux {a : G} (f : HasFlux (P.obj) a) : P.z = a := by
  by_contra ne
  exact (not_nontrivial_iff_subsingleton.mpr (line_off k ne)) f

theorem iso_of_acts (X : Z) (e : X.1 ≅ (L)) (s : ∀ x, ActsBy X (P.central x) (P.c x)) :
    Nonempty (X ≅ P.obj) := by
  let f : X ⟶ P.obj := homOfTransport e.hom (by
    intro a b x p v
    by_cases eq : a = P.z
    · have eq' := (P.target p).mp eq
      subst a b
      rw [s x v,P.acts x _]
      exact map_smul (e.hom.hom.app ⟨P.z⟩).hom _ _
    · exact (line_off k (Ne.symm (mt (P.target p).mpr eq))).elim _ _)
  exact ⟨@Center.isoMk _ _ _ _ _ f (inferInstanceAs (IsIso e.hom))⟩

theorem hasFlux_of_iso {X Y : Z} (e : X ≅ Y) {a : G} (ha : HasFlux X a) : HasFlux Y a := by
  let : Nontrivial ((eval k a).obj ((Center.forget (V)).obj X)) := ha
  exact ((eval k a).mapIso ((Center.forget (V)).mapIso e)).toLinearEquiv.injective.nontrivial

theorem acts_of_iso {X Y : Z} (e : X ≅ Y) {z x : G} {p : z*x=x*z} {c : kˣ}
    (s : ActsBy X p c) : ActsBy Y p c := by
  intro w
  obtain ⟨v,rfl⟩ := ((eval k z).mapIso ((Center.forget (V)).mapIso e)).toLinearEquiv.surjective w
  change centralTransport Y x p (e.hom.f.hom.app ⟨z⟩ v) = _
  rw [← map_centralTransport,s v]
  exact map_smul (e.hom.f.hom.app ⟨z⟩).hom _ _

theorem eq_of_iso {Q : CentralLine h} (e : P.obj ≅ Q.obj) : P = Q := by
  have eq := P.only_flux (hasFlux_of_iso e.symm Q.flux)
  refine CentralLine.ext eq ?_
  funext x
  have t := acts_of_iso e (P.acts x)
  have aux : ∀ a, a = Q.z → ∀ (p : a*x=x*a), ActsBy Q.obj p (P.c x) → P.c x = Q.c x := by
    rintro _ rfl _ s
    exact s.unique (Q.acts x) Q.flux
  exact aux _ eq _ t

private theorem scalar {M : Type u} [AddCommGroup M] [Module k M]
    (e : k ≃ₗ[k] M) (f : M ≃ₗ[k] M) : ∃ c : kˣ, ∀ v, f v = (c : k) • v := by
  let g := (e.trans f).trans e.symm
  refine ⟨Units.mk0 (g 1) (g.map_ne_zero_iff.mpr one_ne_zero),fun v => ?_⟩
  obtain ⟨a,rfl⟩ := e.surjective v
  apply e.symm.injective
  rw [map_smul,e.symm_apply_apply]
  change g a = g 1 * a
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem exists_of_invertible (X : Z) (t : IsTensorInvertible X) :
    ∃ Q : CentralLine h, Nonempty (X ≅ Q.obj) := by
  let : Simple (show V from line k (1 : G)) := inferInstanceAs (Simple (line k (1 : G)))
  let : Simple (𝟙_ (V)) := Simple.of_iso (lineUnitIso ω h).symm
  obtain ⟨z,⟨i⟩⟩ := @GradedVec.line_iso_simple k _ G X.1 ((FusionCenter.invertible_iff X).mp t).simple
  let e : k ≃ₗ[k] X.1.obj.obj ⟨z⟩ := ((lineSelf k z).symm ≪≫ (eval k z).mapIso i).toLinearEquiv
  have hz : HasFlux X z := e.injective.nontrivial
  have p (x : G) : z*x=x*z := by
    have q := ConjugationAction.target_eq z x
    have f := hz.transport q
    have eq : z = rightConjugation x z := by
      by_contra ne
      let := line_off k ne
      exact (not_nontrivial_iff_subsingleton.mpr
        ((eval k (rightConjugation x z)).mapIso i.symm).toLinearEquiv.injective.subsingleton) f
    exact q.trans (congrArg (x * ·) eq.symm)
  choose c s using fun x => scalar e (centralTransport X x (p x))
  have act (x : G) : ActsBy X (p x) (c x) := s x
  let Q : CentralLine h := ⟨z,c,p,fun x y => (act x).mul (act y) (act (x*y)) hz⟩
  exact ⟨Q,Q.iso_of_acts X i.symm act⟩

def unit : (Skeleton (Z))ˣ := ((isTensorInvertible_iff_isUnit _).mp P.invertible).unit

variable (h) in
/-- Central degrees carrying a projective character classify all invertible objects. -/
def equiv : CentralLine h ≃ (Skeleton (Z))ˣ :=
  Equiv.ofBijective unit (by
    constructor
    · intro P Q e
      exact P.eq_of_iso (toSkeleton_eq_toSkeleton_iff.mp (congrArg Units.val e)).some
    · intro u
      let X := (fromSkeleton (Z)).obj u.val
      have hx : toSkeleton X = u.val := toSkeleton_fromSkeleton_obj _
      obtain ⟨P,⟨e⟩⟩ := exists_of_invertible X ((isTensorInvertible_iff_isUnit X).mpr (hx ▸ u.isUnit))
      exact ⟨P,Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨e.symm⟩).trans hx)⟩)

instance : CommGroup (CentralLine h) := (equiv h).commGroup

variable (h) in
/-- Davydov–Simmons, Proposition 2.2.1, with multiplication computed below. -/
def mulEquiv : CentralLine h ≃* (Skeleton (Z))ˣ := (equiv h).mulEquiv

variable (Q : CentralLine h)

def tensorIso : P.obj ⊗ Q.obj ≅ (P*Q).obj := by
  apply Nonempty.some
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [Skeleton.toSkeleton_tensorObj]
  exact congrArg Units.val ((mulEquiv h).map_mul P Q).symm

@[simp] theorem z_mul : (P*Q).z = P.z * Q.z :=
  (P*Q).only_flux (hasFlux_of_iso (P.tensorIso Q) (P.flux.tensor Q.flux))

theorem acts_at {a x : G} (eq : P.z = a) (p : a*x=x*a) : ActsBy P.obj p (P.c x) := by
  subst a
  exact P.acts x

/-- The scalar of the product includes the correction from the associator. -/
theorem c_mul (x : G) :
    (P*Q).c x = conjugationCochain ω x P.z Q.z * (P.c x * Q.c x) := by
  have t : (P.z*Q.z)*x=x*(P.z*Q.z) := by rw [mul_assoc,Q.central,← mul_assoc,P.central,mul_assoc]
  have s := acts_of_iso (P.tensorIso Q).symm ((P*Q).acts_at (P.z_mul Q) t)
  have := P.flux
  have := Q.flux
  obtain ⟨v,hv⟩ := exists_ne (0 : P.obj.1.obj.obj ⟨P.z⟩)
  obtain ⟨w,hw⟩ := exists_ne (0 : Q.obj.1.obj.obj ⟨Q.z⟩)
  have ne : pureTensor P.obj.1.obj Q.obj.1.obj rfl v w ≠ 0 := fun eq =>
    tmul_ne_zero_of_ne_zero k hv hw
      (convolutionι_injective P.obj.1.obj Q.obj.1.obj (rfl : P.z*Q.z=P.z*Q.z)
        (eq.trans (map_zero _).symm))
  have eq := centralTransport_tensor P.obj Q.obj x (P.central x) (Q.central x) t v w
  rw [s _,P.acts x v,Q.acts x w,pureTensor_smul_left,pureTensor_smul_right,
    smul_smul,smul_smul,mul_assoc] at eq
  exact Units.ext (smul_left_injective k ne eq)

variable (h) in
def degree : CentralLine h →* G := MonoidHom.mk' z z_mul

end CentralLine
end CatLib
