/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Braiding
public import CatLib.FusionCategory.FusionChannels.Duality
public import CatLib.TensorCategory.Ribbon.RibbonTrace

/-! # Ribbon twists on self-dual fusion rules

A twist scales every homogeneous component by a unit of the ground field. The
balancing equation can be tested on individual channels. If only equal labels
fuse to the vacuum, evaluation pairs equal degrees, giving the ribbon identity
for any choice of rigid structure.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace CatLib.FusionChannels

variable {I k : Type} [Field k]

/-- Multiply the component of each degree by the corresponding scalar. -/
def scaleDegrees (t : I → k) (X : GradedVec k I) : X ⟶ X :=
  hom fun a ↦ t a • LinearMap.id

@[simp] theorem scaleDegrees_apply (t : I → k) (X : GradedVec k I) (a : I) (x : Fiber X a) :
    component (scaleDegrees t X) a x = t a • x := rfl

/-- Nonzero scalars on simple labels extend to a natural automorphism on all objects. -/
def degreeTwist (t : I → kˣ) : 𝟭 (GradedVec k I) ≅ 𝟭 (GradedVec k I) :=
  NatIso.ofComponents (fun X ↦
    { hom := scaleDegrees (fun a ↦ (t a : k)) X
      inv := scaleDegrees (fun a ↦ ((t a : k)⁻¹)) X
      hom_inv_id := hom_ext fun a ↦ LinearMap.ext fun x ↦ by simp [smul_smul]
      inv_hom_id := hom_ext fun a ↦ LinearMap.ext fun x ↦ by simp [smul_smul] })
    (fun f ↦ hom_ext fun a ↦ LinearMap.ext fun x ↦ by simp)

variable [Fintype I] [DecidableEq I] (N : FusionChannels I)

/-- The usual balancing equation on homogeneous channels implies balancing on a
tensor product of arbitrary graded spaces. -/
theorem degreeTwist_balancing (symm : ∀ a b c, N.allows a b c = N.allows b a c)
    (R : I → I → I → k) (t : I → kˣ)
    (balancing : ∀ a b c, N.allows a b c →
      (t c : k) = (t a : k) * (t b : k) * R a b c * R b a c)
    (X Y : GradedVec k I) :
    (degreeTwist t).hom.app (N.tensor X Y) =
      (N.crossingHom R X Y ≫ N.crossingHom R Y X) ≫
        N.tensorHom ((degreeTwist t).hom.app X) ((degreeTwist t).hom.app Y) := by
  apply hom_ext
  intro c
  apply N.tensor_ext
  intro a b hab x y
  change (t c : k) • N.pure X Y a b c x y = component
    ((N.crossingHom R X Y ≫ N.crossingHom R Y X) ≫
      N.tensorHom (scaleDegrees (fun i ↦ (t i : k)) X) (scaleDegrees (fun i ↦ (t i : k)) Y)) c _
  simp only [component_comp, N.crossingHom_pure symm, map_smul, N.tensorHom_pure,
    scaleDegrees_apply, LinearMap.smul_apply, smul_smul, balancing a b c hab]
  congr 1
  ring

/-- Maps to the vacuum line pair degrees with equal twist. This applies to
evaluation without making any assumption on a basis of the dual. -/
theorem scaleDegrees_pairing (t : I → k)
    (equal : ∀ a b, N.allows a b N.unit → t a = t b)
    (X Y : GradedVec k I) (f : N.tensor X Y ⟶ GradedVec.line k N.unit) :
    N.tensorHom (scaleDegrees t X) (𝟙 Y) ≫ f = N.tensorHom (𝟙 X) (scaleDegrees t Y) ≫ f := by
  apply GradedVec.hom_ext_to_line
  apply ModuleCat.hom_ext
  apply N.tensor_ext
  intro a b hab x y
  change component (_ ≫ f) _ _ = component (_ ≫ f) _ _
  simp [equal a b hab]

end CatLib.FusionChannels

namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

/-- A balancing is ribbon if its two components can slide across every evaluation. -/
theorem BraidingTwist.isRibbon_of_evaluation (t : BraidingTwist C)
    (h : ∀ X : C, (Xᘁ : C) ◁ t.θ.hom.app X ≫ ε_ X (Xᘁ) =
      t.θ.hom.app (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ)) : t.IsRibbon := by
  intro X
  have eq := congrArg (tensorRightHomEquiv (Xᘁ : C) X (Xᘁ : C) (𝟙_ C)) (h X)
  simpa using eq

end CatLib

/-! ## The ribbon structure and dimensions of simple lines -/

namespace CatLib.FusionChannels.Recoupling

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k] {N : FusionChannels I}
variable (A : N.Recoupling k) [BraidedCategory A.Space] [RigidCategory A.Space]
variable (R : I → I → I → k) (t : I → kˣ)
variable (crossing : ∀ X Y : A.Space, (β_ X Y).hom = N.crossingHom R X Y)
variable (symm : ∀ a b c, N.allows a b c = N.allows b a c)
variable (balancing : ∀ a b c, N.allows a b c →
  (t c : k) = (t a : k) * (t b : k) * R a b c * R b a c)
variable (dualTwist : ∀ a b, N.allows a b N.unit → t a = t b)

/-- The degreewise twist is ribbon when paired degrees have the same twist. -/
def ribbon : RibbonStructure A.Space := by
  let twist : BraidingTwist A.Space :=
    { θ := degreeTwist t
      tensor X Y := by
        change _ = ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ _
        rw [crossing, crossing]
        exact N.degreeTwist_balancing symm R t balancing X Y }
  refine ⟨twist, twist.isRibbon_of_evaluation fun X ↦ ?_⟩
  exact (N.scaleDegrees_pairing (fun a ↦ (t a : k)) (fun a b h ↦ congrArg Units.val (dualTwist a b h))
    (Xᘁ : A.Space) X (ε_ X (Xᘁ : A.Space))).symm

/-- The ribbon dimension of a homogeneous line is the product of the cup
normalization, the twist and the exchange phase in the vacuum channel. -/
theorem ribbon_trace_line (a : I) (ha : N.allows a a N.unit)
    (hF : A.F a a a a N.unit N.unit ≠ 0) :
    let r := A.ribbon R t crossing symm balancing dualTwist
    (r.trace (𝟙 (show A.Space from GradedVec.line k a))).asHom =
      ((A.F a a a a N.unit N.unit)⁻¹ * (t a : k) * R a a N.unit) • 𝟙 (𝟙_ A.Space) := by
  let L : A.Space := GradedVec.line k a
  let r := A.ribbon R t crossing symm balancing dualTwist
  change (r.trace (𝟙 L)).asHom = _
  rw [r.trace_eq_closure_of_pairing (A.linePairing a ha hF)]
  change N.lineCup a _ ≫ (𝟙 L ≫ r.θ.hom.app L) ▷ L ≫ (β_ L L).hom ≫ N.lineCap a = _
  rw [Category.id_comp, crossing]
  apply from_line_ext
  change component (N.lineCup a _ ≫ N.tensorHom (scaleDegrees _ (GradedVec.line k a))
    (𝟙 (GradedVec.line k a)) ≫ N.crossingHom R (GradedVec.line k a) (GradedVec.line k a) ≫
    N.lineCap a) N.unit N.unitGenerator =
    ((A.F a a a a N.unit N.unit)⁻¹ * (t a : k) * R a a N.unit) • N.unitGenerator
  simp only [component_comp, lineCup_generator, map_smul, tensorHom_pure, component_id,
    scaleDegrees_apply, LinearMap.smul_apply, crossingHom_pure _ symm, lineCap_generator _ a ha,
    smul_smul]
  congr 1
  ring

/-- Suppose the vacuum exchange cancels the twist on the self-dual line of degree `a`.
If `d` is the inverse vacuum associator coefficient, this line has ribbon dimension `d`. -/
theorem ribbon_trace_line_of_vacuum (a : I) (ha : N.allows a a N.unit)
    (d : k) (dimension : d * A.F a a a a N.unit N.unit = 1)
    (exchange : (t a : k) * R a a N.unit = 1) :
    let r := A.ribbon R t crossing symm balancing dualTwist
    (r.trace (𝟙 (show A.Space from GradedVec.line k a))).asHom = d • 𝟙 (𝟙_ A.Space) := by
  have hF : A.F a a a a N.unit N.unit ≠ 0 := right_ne_zero_of_mul_eq_one dimension
  refine (A.ribbon_trace_line R t crossing symm balancing dualTwist a ha hF).trans ?_
  rw [mul_assoc, exchange, mul_one, ← eq_inv_of_mul_eq_one_left dimension]

end CatLib.FusionChannels.Recoupling
