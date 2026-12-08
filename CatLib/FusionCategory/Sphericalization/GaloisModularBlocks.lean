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

/-- The row of the sign translate of a conjugate vacuum is obtained by
conjugating the sign-translated vacuum entries in every column. The sign
on a column is the ratio of its two twists and belongs to `{1,-1}`. -/
theorem galois_translated_vacuum_row (σ : ℂ ≃+* ℂ)
    {B : ↥(inducedUnitSupport (C := Cover sd))}
    (transfer : HasTransferCharacter (coverPivotal sd) B.1.rep
      (σ.toRingHom.comp (pivotalCharacter (coverPivotal sd))))
    (dim : pivotalDimension ℂ (coverPivotal sd) B.1.rep.1 =
      (∑ i : SimpleClass (Cover sd), pivotalDimension ℂ (coverPivotal sd) i.rep^2) /
        codegree (σ.toRingHom.comp (pivotalCharacter (coverPivotal sd))))
    (W : SimpleClass (Center (Cover sd))) :
    let p := coverPivotal sd
    let r := ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
    let D := ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ p i.rep^2
    let J := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    let s := twistScalar ℂ r (J W) / twistScalar ℂ r W
    (s = 1 ∨ s = -1) ∧ r.sMatrix ℂ (J B.1) W / D = σ (s * pivotalDimension ℂ p W.rep.1 / D) := by
  intro p r D J s
  let t := twistScalar ℂ r
  have nz : t W ≠ 0 := (Vafa.twistUnit ℂ r W).ne_zero
  have sq : s ^ 2 = 1 := by
    change (t (J W) / t W) ^ 2 = 1
    rw [div_pow,show t (J W)^2 = t W^2 from centralSignPerm_twist sd r W,div_self (pow_ne_zero 2 nz)]
  have either : s = 1 ∨ s = -1 := sq_eq_one_iff.mp sq
  have fix : σ s = s := by rcases either with eq | eq <;> simp [eq]
  obtain ⟨v,nv,eval⟩ := transfer
  have tB : t B.1 = 1 := inducedUnitSupport_twist p r (centerBraidingTwist_induced p) _ B.2
  have tJB : t (J B.1) = -1 := by
    have v := centralSignPerm_twist_of_transfer sd B.1 B.2 nv (eval (signObject sd))
    simpa [t,r,p,pivotalCharacter_of,signObject_dimension] using v
  have JJ : J (J W) = W := J.symm_apply_apply W
  have both := twist_mul_sMatrix_orderTwo r (centralSign sd) (centralSign_square sd) B.1 (J W)
  change t (J B.1) * t (J (J W)) * r.sMatrix ℂ (J B.1) (J (J W)) =
    t B.1 * t (J W) * r.sMatrix ℂ B.1 (J W) at both
  rw [JJ,tJB,tB] at both
  have entry : r.sMatrix ℂ (J B.1) W = -s * r.sMatrix ℂ B.1 (J W) := by
    apply mul_left_cancel₀ nz
    change t W * _ = t W * (-(t (J W) / t W) * _)
    field_simp [nz] at *
    linear_combination -both
  have orig := galois_vacuum_entry p (coverPivotal_spherical sd) σ ⟨v,nv,eval⟩ dim (J W)
  change r.sMatrix ℂ B.1 (J W) / D = σ (pivotalDimension ℂ p (J W).rep.1 / D) at orig
  have negdim : pivotalDimension ℂ p (J W).rep.1 = -pivotalDimension ℂ p W.rep.1 :=
    centralSignPerm_dimension sd W
  refine ⟨either,?_⟩
  rw [entry,mul_div_assoc,orig,negdim,neg_div,map_neg,neg_mul_neg,mul_div_assoc,map_mul,fix]

omit [Fintype (SimpleClass (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))]
    [IsFusionCategory ℂ (Center (Cover sd))] in
/-- The two labels are a central constituent and its translate by the central sign. -/
def signLabel {I : Type*} (X : I → SimpleClass (Center (Cover sd))) (b : Bool × I) :
    SimpleClass (Center (Cover sd)) :=
  if b.1 then tensorSimplePerm (centralSign sd) (centralSign_square sd) (X b.2) else X b.2

omit [IsFusionCategory ℂ (Center (Cover sd))] in
private theorem signLabel_injective {I : Type*} (X : I ↪ ↥(inducedUnitSupport (C := Cover sd)))
    (χ : I → GrothendieckRing (Cover sd) →+* ℂ)
    (dim : ∀ i, pivotalDimension ℂ (coverPivotal sd) (X i).1.rep.1 =
      (∑ t : SimpleClass (Cover sd), pivotalDimension ℂ (coverPivotal sd) t.rep^2) / codegree (χ i)) :
    Function.Injective (signLabel sd fun i => (X i).1) := by
  let J := tensorSimplePerm (centralSign sd) (centralSign_square sd)
  have pos i := (InducedUnit.codegree_positive (χ i) (fun k =>
    congrArg (χ i) (GrothendieckRing.of_iso (cover_selfDual sd k.rep).some.symm))).1
  have nz i : codegree (χ i) ≠ 0 := fun h => by simpa [h] using pos i
  have apart i j : (X i).1 ≠ J (X j).1 := by
    intro eq
    have opposite := centralSignPerm_dimension sd (X j).1
    change pivotalDimension ℂ (coverPivotal sd) (J (X j).1).rep.1 = _ at opposite
    rw [← eq,dim,dim] at opposite
    field_simp [nz] at opposite
    rw [← mul_neg] at opposite
    have d := sphericalGlobalDimension_ne_zero (coverPivotal sd) (coverPivotal_spherical sd)
    have neg := congrArg Complex.re (mul_left_cancel₀ d opposite)
    simp only [Complex.neg_re] at neg
    linarith only [pos i,pos j,neg]
  rintro ⟨t,i⟩ ⟨u,j⟩ eq
  cases t <;> cases u
  · exact Prod.ext rfl (X.injective (Subtype.ext eq))
  · exact False.elim (apart i j eq)
  · exact False.elim (apart j i eq.symm)
  · exact Prod.ext rfl (X.injective (Subtype.ext (J.injective eq)))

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
      Function.Injective (signLabel sd fun g => (B g).1) ∧
      Function.Injective (signLabel sd fun i => (A i).1) ∧
      (∀ g W, (r.sMatrix ℂ (B g).1 W / D = σ g (pivotalDimension ℂ p W.rep.1 / D)) ∧
        (let s := twistScalar ℂ r (J W) / twistScalar ℂ r W
         (s=1 ∨ s= -1) ∧ r.sMatrix ℂ (J (B g).1) W / D = σ g (s * pivotalDimension ℂ p W.rep.1 / D))) ∧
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
  refine ⟨B,A,signLabel_injective sd B ψ (fun g => (hB g).1),
    signLabel_injective sd A χ (fun i => (hA i).1),fun g W =>
      ⟨galois_vacuum_entry p h (σ g) (hB g).2 (hB g).1 W,
       galois_translated_vacuum_row sd (σ g) (hB g).2 (hB g).1 W⟩,
    fun g => ⟨(tb g).1,(tb g).2.trans (signB g)⟩,ta,fun g i => ?_⟩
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
