/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:22:12 +08:00
-/
module

public import CatLib.ModularFunctor.SectorIsometry
public import CatLib.FusionCategory.Pointed.BraidedQuadratic

/-! # Intrinsic comparison of pointed characteristic sectors

For a pointed braided fusion category with simple ribbon dimensions one,
the self-braiding form on the units of the skeleton recovers the twists.
This removes the choice of pre-metric labelling from the sector comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Matrix FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k C G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] [CommGroup G]
    (r : RibbonStructure C) (hm : r.IsModular k) (γ : FusionGrading k C G)

/-- In multiplicative simple labels, a grading gives a homomorphism on labels. -/
def FusionGrading.labelHom {L : Type*} [Group L] (e : L ≃ SimpleClass C)
    (hmul : ∀ x y, Nonempty ((e x).rep ⊗ (e y).rep ≅ (e (x * y)).rep)) : L →* G :=
  MonoidHom.mk' (fun l => γ.degree (e l)) fun x y =>
    γ.mul_degree _ _ _ ((fusion_coeff_ne_zero_iff k _ _ _).mpr
      ⟨(hmul x y).some.inv, fun h => id_nonzero (e (x*y)).rep
        (by rw [← (hmul x y).some.inv_hom_id, h, Limits.zero_comp])⟩)

namespace ModularFunctor.GradedSurgery

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    [Finite G] {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    (pt : IsPointedTensorCategory (C := C))
    (hd : ∀ i, ribbonSimpleDimensionOver k r i = 1)
    {c : G} (hc : c * c = 1)
    (htc : ∀ χ : G →* kˣ, r.θ.hom.app (γ.characterObject (r.isMugerNondegenerate_of_isModular k hm) χ) =
      (χ c : k) • 𝟙 _)
    (D : kˣ) (hD : (D : k) ^ 2 = ∑ i, ribbonSimpleDimensionOver k r i ^ 2)

include pt hd hc htc hD

/-- Equal free ranks and isometric torsion pairings give a bijection of
characteristic degrees preserving every normalized sector of a pointed category. -/
theorem match_of_pointed_isometry {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {φ : (ι → ℤ) →+ X} {ψ : (κ → ℤ) →+ Y}
    {l : AddCommGroup.torsion X →+ AddCommGroup.torsion X →+ AddCircle (1 : ℚ)}
    {l' : AddCommGroup.torsion Y →+ AddCommGroup.torsion Y →+ AddCircle (1 : ℚ)}
    (hA : A.IsSymm) (hB : B.IsSymm) (hφ : A.Presents φ) (hψ : B.Presents ψ)
    (hl : A.PresentsLinkingPairing φ l) (hl' : B.PresentsLinkingPairing ψ l')
    (hr : Module.finrank ℤ X = Module.finrank ℤ Y)
    (p : AddCommGroup.torsion X ≃+ AddCommGroup.torsion Y)
    (h : ∀ x y, l' (p x) (p y) = l x y) :
    ∃ F : {y : ι → G // IsCharacteristic A c y} ≃ {z : κ → G // IsCharacteristic B c z},
      ∀ y, surgerySector r hm γ D A y.val = surgerySector r hm γ D B (F y).val := by
  let := FusionCategory.simpleUnit (C := C) k
  let e := (simpleClassEquivTensorUnits pt).symm
  let := Fintype.ofEquiv _ e.symm
  let split := hasScalarEnd_unit k (C := C)
  let q := PointedBraiding.preMetricForm split
  have rep (x : (Skeleton C)ˣ) : toSkeleton (e x).rep = x.val :=
    congrArg Units.val (e.symm_apply_apply x)
  have hmul (x y : (Skeleton C)ˣ) :
      Nonempty ((e x).rep ⊗ (e y).rep ≅ (e (x * y)).rep) := by
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [Skeleton.toSkeleton_tensorObj, rep, rep, rep, Units.val_mul]
  have twist (x : (Skeleton C)ˣ) : twistScalar k r (e x) = (q.q x : k) := by
    obtain ⟨f⟩ : Nonempty ((e x).rep ≅ PointedBraiding.rep x) :=
      toSkeleton_eq_toSkeleton_iff.mp ((rep x).trans (toSkeleton_fromSkeleton_obj x.val).symm)
    have ht := pivotalTwist_of_self_braiding k r.toBraidingTwist.toPivotal (e x).rep
      (hd _) _ (PointedBraiding.self_spec_of_iso split f)
    rw [pivotalBraidingTwist_toPivotal] at ht
    exact twistScalar_of_iso r _ (Iso.refl _) ht
  exact match_of_isometry r hm γ q e (γ.labelHom e hmul) (fun _ => rfl)
    hmul (fun x => hd (e x)) twist hc D htc hD hA hB hφ hψ hl hl' hr p h

end ModularFunctor.GradedSurgery
end CatLib
