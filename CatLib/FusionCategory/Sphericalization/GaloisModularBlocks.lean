module

public import CatLib.FusionCategory.Center.GaloisModularRows
public import CatLib.FusionCategory.Sphericalization.SignTranslateTwist
public import CatLib.Modular.OrderTwoRows

/-! # The ordinary and signed modular coordinates of a conjugate vacuum row

In the two rows for a conjugate of the vacuum and its central-sign translate,
the difference cancels the ordinary columns and doubles the signed columns.
Both columns of each signed pair have the same squared absolute coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] (sd : SelfDualSimples C)
    [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))]

omit [Fintype (SimpleClass (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))] in
/-- Evaluating the transfer row of a character on the sign translate of a
central column multiplies the entry by its value on the negative unit. -/
theorem sMatrix_sign_column {a : SimpleClass (Center (Cover sd))}
    {χ : GrothendieckRing (Cover sd) →+* ℂ}
    (transfer : HasTransferCharacter (coverPivotal sd) a.rep χ) (j : SimpleClass (Center (Cover sd))) :
    let r := ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)
    let J := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    r.sMatrix ℂ a (J j) = χ (GrothendieckRing.of (signObject sd)) * r.sMatrix ℂ a j := by
  intro r J
  let p := coverPivotal sd
  have row := sMatrix_eq_transfer_character p r (centerBraidingTwist_induced p) transfer
  let iso := (Center.forget (Cover sd)).mapIso (tensorSimplePermRep (centralSign sd) (centralSign_square sd) j)
  have obj : GrothendieckRing.of (J j).rep.1 =
      GrothendieckRing.of (signObject sd) * GrothendieckRing.of j.rep.1 :=
    (GrothendieckRing.of_iso iso).trans (GrothendieckRing.of_tensor _ _)
  rw [row,row,obj,map_mul,mul_assoc]

omit [Fintype (SimpleClass (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]
    [IsFusionCategory ℂ (Center (Cover sd))] in
private theorem signValue_sq (χ : GrothendieckRing (Cover sd) →+* ℂ) :
    χ (GrothendieckRing.of (signObject sd)) ^ 2 = 1 := by
  rw [sq,← map_mul,← GrothendieckRing.of_tensor,GrothendieckRing.of_iso (signObject_square sd),
    GrothendieckRing.of_unit,map_one]

/-- The four entries indexed by a character, a conjugate of the vacuum,
and the central-sign translates of both. The normalization is the global
dimension of the spherical cover and the sign is the character on ε. -/
theorem exists_galois_sign_blocks {G I : Type*} (σ : G → ℂ ≃+* ℂ)
    (distinct : Function.Injective fun g => (σ g).toRingHom.comp (pivotalCharacter (coverPivotal sd)))
    (χ : I → GrothendieckRing (Cover sd) →+* ℂ) (inj : Function.Injective χ) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let D := ∑ a : SimpleClass (Cover sd), pivotalDimension ℂ p a.rep^2
    let J := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    ∃ (B : G ↪ ↥(inducedUnitSupport (C := Cover sd))) (A : I ↪ ↥(inducedUnitSupport (C := Cover sd))),
      (∀ g, twistScalar ℂ r (B g).1 = 1 ∧ twistScalar ℂ r (J (B g).1) = -1) ∧
      (∀ i, twistScalar ℂ r (A i).1 = 1 ∧
        twistScalar ℂ r (J (A i).1) = χ i (GrothendieckRing.of (signObject sd))) ∧
      ∀ g i, let c := (σ g (codegree (χ i)))⁻¹
        let ε := χ i (GrothendieckRing.of (signObject sd))
        r.sMatrix ℂ (B g).1 (A i).1 / D = c ∧
        r.sMatrix ℂ (B g).1 (J (A i).1) / D = -c ∧
        r.sMatrix ℂ (J (B g).1) (A i).1 / D = ε * c ∧
        r.sMatrix ℂ (J (B g).1) (J (A i).1) / D = -(ε * c) := by
  intro p r D J
  let ψ g := (σ g).toRingHom.comp (pivotalCharacter p)
  have h := coverPivotal_spherical sd
  have dual : SelfDualSimples (Cover sd) := fun i => cover_selfDual sd i.rep
  obtain ⟨B,hB⟩ := constituents_with_transfer_of_selfDual_characters p h dual ψ distinct
  obtain ⟨A,hA⟩ := constituents_with_transfer_of_selfDual_characters p h dual χ inj
  have signB g : ψ g (GrothendieckRing.of (signObject sd)) = -1 := by
    simp [ψ,p,pivotalCharacter_of,signObject_dimension]
  have twisted {X : ↥(inducedUnitSupport (C := Cover sd))} {f : GrothendieckRing (Cover sd) →+* ℂ}
      (hf : HasTransferCharacter p X.1.rep f) :
      twistScalar ℂ r X.1 = 1 ∧ twistScalar ℂ r (J X.1) = f (GrothendieckRing.of (signObject sd)) := by
    obtain ⟨v,nv,eval⟩ := hf
    exact ⟨inducedUnitSupport_twist p r (centerBraidingTwist_induced p) _ X.2,
      centralSignPerm_twist_of_transfer sd X.1 X.2 nv (eval _)⟩
  have tb g := (twisted (X := B g) (hB g).2)
  have ta i := (twisted (X := A i) (hA i).2)
  refine ⟨B,A,fun g => ⟨(tb g).1,(tb g).2.trans (signB g)⟩,ta,fun g i => ?_⟩
  dsimp only
  have ab : r.sMatrix ℂ (B g).1 (A i).1 / D = (σ g (codegree (χ i)))⁻¹ := by
    rw [galois_vacuum_entry p h (σ g) (hB g).2 (hB g).1, (hA i).1]
    change σ g (D / codegree (χ i) / D) = _
    have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero p h
    simp [div_eq_mul_inv,D,nz,mul_comm]
  have lower := sMatrix_sign_column sd (hA i).2 (B g).1
  change r.sMatrix ℂ (A i).1 (J (B g).1) = χ i (GrothendieckRing.of (signObject sd)) *
    r.sMatrix ℂ (A i).1 (B g).1 at lower
  rw [sMatrix_swap r (A i).1 (J (B g).1),sMatrix_swap r (A i).1 (B g).1] at lower
  have cross := twist_mul_sMatrix_orderTwo r (centralSign sd) (centralSign_square sd) (B g).1 (A i).1
  change twistScalar ℂ r (J (B g).1) * twistScalar ℂ r (J (A i).1) * _ = _ at cross
  rw [(tb g).2,signB,(ta i).2,(tb g).1,(ta i).1] at cross
  simp only [neg_one_mul,one_mul] at cross
  have last := congrArg (fun z => -χ i (GrothendieckRing.of (signObject sd)) * z) cross
  rw [← mul_assoc,neg_mul_neg,← sq,signValue_sq,one_mul] at last
  refine ⟨ab,?_,?_,?_⟩
  · have upper := sMatrix_sign_column sd (hB g).2 (A i).1
    change r.sMatrix ℂ (B g).1 (J (A i).1) = ψ g (GrothendieckRing.of (signObject sd)) * _ at upper
    rw [upper,signB,neg_one_mul,neg_div,ab]
  · rw [lower,mul_div_assoc,ab]
  · rw [last,mul_div_assoc,ab,neg_mul]

end CatLib.SelfDualSphericalization
