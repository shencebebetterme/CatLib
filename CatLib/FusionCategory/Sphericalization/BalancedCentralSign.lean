/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:31:10 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BalancedSignSector
public import CatLib.FusionCategory.Center.NegativeInvolutionRows
public import CatLib.FusionCategory.Center.InductionProjectionFormula

/-! # The canonical central sign in the balanced sphericalization -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] centerRigid
attribute [local instance 2000] RightRigidCategory.rightDual
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The negative lift of the tensor unit. -/
abbrev signObject : Cover C := opposite C (𝟙_ (Cover C))

/-- Tensoring with the negative unit on the left negates the lift. -/
def signLeft (A : Cover C) : signObject C ⊗ A ≅ opposite C A :=
  oppositeTensorLeft C _ A ≪≫ oppositeIso C (λ_ A)

/-- Tensoring with the negative unit on the right negates the lift. -/
def signRight (A : Cover C) : A ⊗ signObject C ≅ opposite C A :=
  oppositeTensorRight C A _ ≪≫ oppositeIso C (ρ_ A)

/-- The isomorphism with the negative unit on opposite sides of a lift. -/
def signCross (A : Cover C) : signObject C ⊗ A ≅ A ⊗ signObject C := by
  refine SphericalCover.isoMk ((λ_ A.obj) ≪≫ (ρ_ A.obj).symm) ?_
  have h := (signLeft C A ≪≫ (signRight C A).symm).hom.2
  change (((𝟙 _ ≫ (λ_ A.obj).hom) ≫ ((ρ_ A.obj).inv ≫ 𝟙 _))) ≫ _ =
    _ ≫ (doubleDual C).map (((𝟙 _ ≫ (λ_ A.obj).hom) ≫ ((ρ_ A.obj).inv ≫ 𝟙 _))) at h
  change ((λ_ A.obj).hom ≫ (ρ_ A.obj).inv) ≫ _ =
    _ ≫ (doubleDual C).map ((λ_ A.obj).hom ≫ (ρ_ A.obj).inv)
  simpa only [Category.id_comp,Category.comp_id] using h

/-- The negative unit with the half-braiding induced by the two unitors. -/
def centralSign : Center (Cover C) :=
  ⟨signObject C,{
    β := signCross C
    monoidal := fun A B => by
      apply Subtype.ext
      change (λ_ (A.obj ⊗ B.obj)).hom ≫ (ρ_ (A.obj ⊗ B.obj)).inv =
        (α_ _ _ _).inv ≫ (((λ_ A.obj).hom ≫ (ρ_ A.obj).inv) ▷ B.obj) ≫ (α_ _ _ _).hom ≫
          (A.obj ◁ ((λ_ B.obj).hom ≫ (ρ_ B.obj).inv)) ≫ (α_ _ _ _).inv
      monoidal
    naturality := fun {A B} f => by
      apply Subtype.ext
      change ((𝟙_ C) ◁ f.1) ≫ (λ_ B.obj).hom ≫ (ρ_ B.obj).inv =
        ((λ_ A.obj).hom ≫ (ρ_ A.obj).inv) ≫ (f.1 ▷ (𝟙_ C))
      rw [← Category.assoc,leftUnitor_naturality,Category.assoc,rightUnitor_inv_naturality f.1,Category.assoc] }⟩

/-- The central sign has order two in the center itself. -/
def centralSign_square : centralSign C ⊗ centralSign C ≅ 𝟙_ (Center (Cover C)) := by
  let U := 𝟙_ (Cover C)
  let d : opposite C (opposite C U) ≅ U := SphericalCover.isoMk (Iso.refl U.obj) (by
    change 𝟙 _ ≫ U.lift.1.hom = U.lift.opposite.opposite.1.hom ≫ (doubleDual C).map (𝟙 _)
    simp [NormalizedLift.opposite_hom])
  let e := signLeft C (signObject C) ≪≫ d
  let f : centralSign C ⊗ centralSign C ⟶ 𝟙_ (Center (Cover C)) := {
    f := e.hom
    comm := fun A => by
      apply Subtype.ext
      let u : (𝟙_ C) ⊗ (𝟙_ C) ⟶ (𝟙_ C) := (𝟙 _ ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _
      let b : (𝟙_ C) ⊗ A.obj ⟶ A.obj ⊗ (𝟙_ C) := (λ_ A.obj).hom ≫ (ρ_ A.obj).inv
      change (u ▷ A.obj) ≫ b = ((α_ _ _ _).hom ≫ ((𝟙_ C) ◁ b) ≫ (α_ _ _ _).inv ≫
        (b ▷ (𝟙_ C)) ≫ (α_ _ _ _).hom) ≫ (A.obj ◁ u)
      dsimp only [u,b]
      monoidal }
  let : IsIso f.f := inferInstanceAs (IsIso e.hom)
  exact Center.isoMk f

/-- The self-monodromy of the negative lift of the unit is trivial. -/
theorem centralSign_self : (doubleBraiding (centralSign C) (centralSign C)).hom = 𝟙 _ := by
  apply Center.ext
  apply Subtype.ext
  change ((λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv) ≫ ((λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv) = 𝟙 _
  monoidal

theorem signObject_dimension : pivotalDimension ℂ (coverPivotal C) (signObject C) = -1 := by
  rw [coverPivotal_dimension]
  change quantumDimensionLinear ℂ (𝟙_ C) ((-1 : ℂ) • (lift C (𝟙_ C)).1.hom) = -1
  rw [map_smul,BalancedCover.lift_unit]
  change (-1 : ℂ) * ((TensorCategory.unitEndEquiv (C := C) (k := ℂ)).symm (leftQuantumTrace doubleDualUnit.hom)) = -1
  rw [leftQuantumTrace_doubleDualUnit,map_one,mul_one]

/-- The negative and positive lifts of the unit have the same underlying
Drinfeld map, while their pivotal components differ by the sign. -/
theorem centralSign_twist :
    (centerBraidingTwist (coverPivotal C)).θ.hom.app (centralSign C) =
      (-1 : ℂ) • 𝟙 (centralSign C) := by
  let p := coverPivotal C
  let S := centralSign C
  let U : Center (Cover C) := 𝟙_ _
  have same : (centerDrinfeld S).1 = (centerDrinfeld U).1 := by rfl
  have unit := centerBraidingTwist_induced p U
  rw [show (centerBraidingTwist p).θ.hom.app U = 𝟙 U from twist_tensorUnit _, Center.id_f] at unit
  change 𝟙 U.1 ≫ centerDrinfeld U = p.iso.hom.app U.1 at unit
  rw [Category.id_comp] at unit
  have comp := congrArg Subtype.val (centerBraidingTwist_induced p S)
  have dr : (centerDrinfeld S).1 = (p.iso.hom.app U.1).1 :=
    same.trans (congrArg Subtype.val unit)
  let u := (SphericalCover.forget _).mapIso (p.iso.app U.1)
  let : IsIso (p.iso.hom.app U.1).1 := inferInstanceAs (IsIso u.hom)
  apply Center.ext
  apply Subtype.ext
  apply (cancel_mono (p.iso.hom.app U.1).1).mp
  change ((centerBraidingTwist p).θ.hom.app S).f.1 ≫ (p.iso.hom.app U.1).1 =
    ((-1 : ℂ) • 𝟙 (𝟙_ C)) ≫ (p.iso.hom.app U.1).1
  rw [Linear.smul_comp, Category.id_comp, ← dr]
  exact comp.trans (by rw [dr]; rfl)

/-- The central involution furnishing the ordinary and signed modular rows
for arbitrary duality on simples. -/
def negativeCentralInvolution : NegativeCentralInvolution (coverPivotal C) :=
  ⟨centralSign C,centralSign_square C,signObject_dimension C,centralSign_twist C⟩

open InducedUnit CharacterProjector

variable [Fintype (SimpleClass (Cover C))] [IsFusionCategory ℂ (Center (Cover C))]
    [Fintype (SimpleClass (Center (Cover C)))]

/-- On an induced-unit constituent, the unsquared twist after translation by
the sign equals the transfer character evaluated at that sign. -/
theorem centralSignPerm_twist_of_transfer (b : SimpleClass (Center (Cover C)))
    (hb : b ∈ inducedUnitSupport (C := Cover C))
    {f : b.rep.1 ⟶ 𝟙_ (Cover C)} (hf : f ≠ 0) {x : ℂ}
    (hx : transfer (coverPivotal C) (signObject C) b.rep f = x • f) :
    let r := ribbonCenterOfSpherical ℂ (coverPivotal C) (coverPivotal_spherical C)
    twistScalar ℂ r (tensorSimplePerm (centralSign C) (centralSign_square C) b) = x :=
  InducedUnit.twist_translate_of_negative_involution (coverPivotal C) (coverPivotal_spherical C)
    (centralSign C) (centralSign_square C) (signObject_dimension C) (centralSign_twist C) b hb hf hx


end CatLib.IntrinsicSphericalization
