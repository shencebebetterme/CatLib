/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:42:30 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSubcategory
public import Mathlib.GroupTheory.OrderOfElement

/-! # Flux supports and scalar restrictions of central objects

Any tensor-closed collection containing the unit has a normal support subgroup
for finite G. A subgroup acting by common scalars on its fluxes determines an
equivariant family of projective characters.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec
open scoped TensorProduct
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}
  {X Y : Center (TwistedGradedVec ω h)} {a b c d x : G}

/-- Nonzero homogeneous vectors tensor to give a nonzero vector in degree ab. -/
theorem HasFlux.tensor (ha : HasFlux X a) (hb : HasFlux Y b) : HasFlux (X ⊗ Y) (a*b) := by
  obtain ⟨v,hv⟩ := exists_ne (0 : X.1.obj.obj ⟨a⟩)
  obtain ⟨w,hw⟩ := exists_ne (0 : Y.1.obj.obj ⟨b⟩)
  refine ⟨pureTensor X.1.obj Y.1.obj rfl v w, 0, fun eq => ?_⟩
  exact tmul_ne_zero_of_ne_zero k hv hw (convolutionι_injective X.1.obj Y.1.obj (rfl : a*b=a*b)
    (eq.trans (map_zero _).symm))

/-- Transport along ax = xb preserves nonvanishing of fibres. -/
theorem HasFlux.transport (ha : HasFlux X a) (p : a*x=x*b) : HasFlux X b :=
  (centralTransport X x p).injective.nontrivial

/-- The fluxes appearing in a monoidal collection form a submonoid of G. -/
def fluxMonoid (S : ObjectProperty (Center (TwistedGradedVec ω h))) [S.IsMonoidal] :
    Submonoid G where
  carrier := {a | ∃ Z, S Z ∧ HasFlux Z a}
  one_mem' := ⟨_, S.prop_unit, (convolutionUnitAtOne k G).toLinearEquiv.symm.injective.nontrivial⟩
  mul_mem' := by
    rintro _ _ ⟨U,hu,fu⟩ ⟨V,hv,fv⟩
    exact ⟨U ⊗ V, ObjectProperty.prop_tensor hu hv, fu.tensor fv⟩

variable [Finite G] (S : ObjectProperty (Center (TwistedGradedVec ω h))) [S.IsMonoidal]

/-- The subgroup K_S = {a | X_a ≠ 0 for some X ∈ S}. Finiteness turns the
support monoid into a group, even before imposing closure under duals. -/
def fluxGroup : Subgroup G where
  toSubmonoid := fluxMonoid S
  inv_mem' := by
    intro a ha
    change a⁻¹ ∈ fluxMonoid S
    rw [← one_mul a⁻¹, ← pow_one a, ← pow_orderOf_eq_one a, ← pow_sub a (orderOf_pos a)]
    exact pow_mem ha _

theorem mem_fluxGroup : a ∈ fluxGroup S ↔ ∃ Z, S Z ∧ HasFlux Z a := Iff.rfl

/-- Conjugation by G preserves K_S because the transports are invertible. -/
instance fluxGroup_normal : (fluxGroup S).Normal where
  conj_mem := by
    rintro a ⟨Z,hz,fa⟩ x
    exact ⟨Z,hz,fa.transport (show a*x⁻¹=x⁻¹*(x*a*x⁻¹) by simp [← mul_assoc])⟩

omit [Finite G] in
theorem ActsBy.mul {p : a*b=b*a} {q : a*c=c*a} {r : a*(b*c)=(b*c)*a}
    {s t u : kˣ} (hs : ActsBy X p s) (ht : ActsBy X q t) (hu : ActsBy X r u)
    (ha : HasFlux X a) : s*t = doubleTheta ω a b c * u := by
  obtain ⟨v,hv⟩ := exists_ne (0 : X.1.obj.obj ⟨a⟩)
  have eq := centralTransport_comp X b c p q v r
  rw [hs v,map_smul,ht v,hu v,smul_smul,smul_smul] at eq
  exact Units.ext (smul_left_injective k hv eq)

omit [Finite G] in
/-- Comparing the paths bx and xd gives the conjugation rule for the scalars. -/
theorem ActsBy.conjugate {p : a*b=b*a} {q : c*d=d*c} {s t : kˣ}
    (hs : ActsBy X p s) (ht : ActsBy X q t) (ha : HasFlux X a)
    (ax : a*x=x*c) (bx : b*x=x*d) :
    doubleTheta ω a b x * t = doubleTheta ω a x d * s := by
  obtain ⟨v,hv⟩ := exists_ne (0 : X.1.obj.obj ⟨a⟩)
  have l : a*(b*x)=(b*x)*c := by rw [← mul_assoc,p,mul_assoc,ax,mul_assoc]
  have r : a*(x*d)=(x*d)*c := by rw [← bx,l]
  have e := centralTransport_comp X b x p ax v l
  have f := centralTransport_comp X x d ax q v r
  rw [hs v,map_smul] at e
  rw [ht] at f
  have same : centralTransport X (b*x) l v = centralTransport X (x*d) r v := by
    congr 2
  rw [same] at e
  have nz := (map_ne_zero_iff (centralTransport X x ax)
    (centralTransport X x ax).injective).mpr hv
  apply Units.ext
  apply smul_left_injective k nz
  simp only [Units.val_mul, ← smul_smul, f, e]
  exact smul_comm _ _ _

/-- Scalar action on every occurring fibre gives the twisted character law
and G-invariance on the full support subgroup. -/
theorem invariant_of_scalars (H : Subgroup G) (normal : H.Normal) (B : G → G → kˣ)
    (comm : ∀ {a b}, a ∈ fluxGroup S → b ∈ H → a*b=b*a)
    (scalar : ∀ {Z a b} (hz : S Z) (ha : HasFlux Z a) (hb : b ∈ H),
      ActsBy Z (comm (show a ∈ fluxGroup S from ⟨Z,hz,ha⟩) hb) (B a b)) :
    IsInvariantProjectiveFamily ω (fluxGroup S) H B where
  mul := by
    rintro a b c ⟨Z,hz,fa⟩ hb hc
    exact (scalar hz fa hb).mul (scalar hz fa hc) (scalar hz fa (H.mul_mem hb hc)) fa
  invariant := by
    rintro a b c d x ⟨Z,hz,fa⟩ hb ax bx
    have e : x⁻¹*b*x=d := by rw [mul_assoc,bx,inv_mul_cancel_left]
    have hd : d ∈ H := e ▸ normal.conj_mem' b hb x
    exact (scalar hz fa hb).conjugate (scalar hz (fa.transport ax) hd) fa ax bx

end CatLib.TwistedGradedVec
