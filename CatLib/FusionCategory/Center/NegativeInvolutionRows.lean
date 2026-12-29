/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:35:26 +08:00
-/
module

public import CatLib.FusionCategory.Center.DualCodegreeColumns
public import CatLib.FusionCategory.Center.GaloisModularRows
public import CatLib.FusionCategory.Center.NegativeInvolutionTwist
public import CatLib.Modular.OrderTwoRows

/-! # Galois rows and signed character blocks for a negative central involution -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CharacterProjector InducedUnit
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- A central involution of pivotal dimension and twist minus one whose
self-monodromy is the identity. The sphericalization sign has these properties. -/
structure NegativeCentralInvolution (p : PivotalStructure C) where
  obj : Center C
  square : obj ⊗ obj ≅ 𝟙_ (Center C)
  dimension : pivotalDimension ℂ p obj.1 = -1
  twist : (centerBraidingTwist p).θ.hom.app obj = (-1:ℂ) • 𝟙 obj

namespace NegativeCentralInvolution
variable {p : PivotalStructure C} (hs : p.IsSpherical) (Z : NegativeCentralInvolution p)
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] [IsFusionCategory ℂ (Center C)] in
/-- Balancing at the square of the sign forces its self-monodromy to be trivial. -/
theorem self : (doubleBraiding Z.obj Z.obj).hom = 𝟙 _ := by
  let r := centerBraidingTwist p
  have nat := r.θ.hom.naturality Z.square.hom
  change Z.square.hom ≫ r.θ.hom.app (𝟙_ (Center C)) =
    r.θ.hom.app (Z.obj ⊗ Z.obj) ≫ Z.square.hom at nat
  have balanced : r.θ.hom.app (Z.obj ⊗ Z.obj) = (doubleBraiding Z.obj Z.obj).hom := by
    rw [r.tensor,show r.θ.hom.app Z.obj = _ from Z.twist,MonoidalCategory.tensorHom_def]
    simp only [MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,id_whiskerRight,whiskerLeft_id,
      Linear.comp_smul,Category.comp_id,smul_smul,neg_one_mul,neg_neg,one_smul]
  rw [twist_tensorUnit,balanced] at nat
  simp only [Functor.id_obj,Category.comp_id] at nat
  exact (cancel_mono Z.square.hom).mp (nat.symm.trans (Category.id_comp _).symm)

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] [IsFusionCategory ℂ (Center C)] in
theorem sign_dimension (b : SimpleClass (Center C)) :
    pivotalDimension ℂ p ((tensorSimplePerm Z.obj Z.square b).rep.1) = -pivotalDimension ℂ p b.rep.1 := by
  let e := (Center.forget C).mapIso (tensorSimplePermRep Z.obj Z.square b)
  have q := congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (pivotalDimension_iso p e)
  change pivotalDimension ℂ p ((tensorSimplePerm Z.obj Z.square b).rep.1) = pivotalDimension ℂ p (Z.obj.1 ⊗ b.rep.1) at q
  rw [q,pivotalDimension_tensor,Z.dimension,neg_one_mul]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
theorem sign_twist_square (r : RibbonStructure (Center C)) (b : SimpleClass (Center C)) :
    twistScalar ℂ r (tensorSimplePerm Z.obj Z.square b)^2 = twistScalar ℂ r b^2 := by
  let : (tensorLeft Z.obj).IsEquivalence := (tensorLeftEquivalenceOfInverse Z.square Z.square).isEquivalence_functor
  let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit ℂ
  let : Simple (Z.obj ⊗ 𝟙_ (Center C)) := simple_obj (tensorLeft Z.obj) (𝟙_ _)
  let : Simple Z.obj := Simple.of_iso (ρ_ Z.obj).symm
  let : Simple (Z.obj ⊗ b.rep) := simple_obj (tensorLeft Z.obj) b.rep
  change twistScalar ℂ r (SimpleClass.of (Z.obj ⊗ b.rep)) ^ 2 = twistScalar ℂ r b ^ 2
  simpa only [SimpleClass.of_rep] using twistSquare_tensor_orderTwo r Z.obj b.rep Z.square Z.self

omit [Fintype (SimpleClass (Center C))] in
private theorem galois_vacuum_entry_dual (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃+* ℂ) {b : SimpleClass (Center C)}
    (transfer : HasTransferCharacter p b.rep (σ.toRingHom.comp (pivotalCharacter p)))
    (dim : pivotalDimension ℂ p b.rep.1 = (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2) /
      dualCodegree (σ.toRingHom.comp (pivotalCharacter p))) (j : SimpleClass (Center C)) :
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep^2
    (ribbonCenterOfSpherical ℂ p hs).sMatrix ℂ b j / D = σ (pivotalDimension ℂ p j.rep.1 / D) := by
  apply galois_vacuum_entry p hs σ transfer
  rw [dualCodegree_conjugate_pivotal p hs σ] at dim
  simpa [codegree] using dim

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
/-- Evaluating the transfer row of a character on the sign translate of a
central column multiplies the entry by its value on the negative unit. -/
theorem sMatrix_sign_column {a : SimpleClass (Center C)}
    {χ : GrothendieckRing C →+* ℂ}
    (transfer : HasTransferCharacter p a.rep χ) (j : SimpleClass (Center C)) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let J := tensorSimplePerm Z.obj Z.square
    r.sMatrix ℂ a (J j) = χ (GrothendieckRing.of Z.obj.1) * r.sMatrix ℂ a j := by
  intro r J
  have row := sMatrix_eq_transfer_character p r (centerBraidingTwist_induced p) transfer
  let iso := (Center.forget C).mapIso (tensorSimplePermRep Z.obj Z.square j)
  have obj : GrothendieckRing.of (J j).rep.1 =
      GrothendieckRing.of Z.obj.1 * GrothendieckRing.of j.rep.1 :=
    (GrothendieckRing.of_iso iso).trans (GrothendieckRing.of_tensor _ _)
  rw [row,row,obj,map_mul,mul_assoc]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    [IsFusionCategory ℂ (Center C)] in
theorem signValue_sq (χ : GrothendieckRing C →+* ℂ) :
    χ (GrothendieckRing.of Z.obj.1) ^ 2 = 1 := by
  let e : Z.obj.1 ⊗ Z.obj.1 ≅ 𝟙_ C := (Center.forget C).mapIso Z.square
  rw [sq,← map_mul,← GrothendieckRing.of_tensor,GrothendieckRing.of_iso e,
    GrothendieckRing.of_unit,map_one]

/-- The row of the sign translate of a conjugate vacuum is obtained by
conjugating the sign-translated vacuum entries in every column. The sign
on a column is the ratio of its two twists and belongs to `{1,-1}`. -/
theorem galois_translated_vacuum_row (σ : ℂ ≃+* ℂ)
    {B : ↥(inducedUnitSupport (C := C))}
    (transfer : HasTransferCharacter p B.1.rep
      (σ.toRingHom.comp (pivotalCharacter p)))
    (dim : pivotalDimension ℂ p B.1.rep.1 =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2) /
        dualCodegree (σ.toRingHom.comp (pivotalCharacter p)))
    (W : SimpleClass (Center C)) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
    let J := tensorSimplePerm Z.obj Z.square
    let s := twistScalar ℂ r (J W) / twistScalar ℂ r W
    (s = 1 ∨ s = -1) ∧ r.sMatrix ℂ (J B.1) W / D = σ (s * pivotalDimension ℂ p W.rep.1 / D) := by
  intro r D J s
  let t := twistScalar ℂ r
  have nz : t W ≠ 0 := (Vafa.twistUnit ℂ r W).ne_zero
  have sq : s ^ 2 = 1 := by
    change (t (J W) / t W) ^ 2 = 1
    rw [div_pow,show t (J W)^2 = t W^2 from sign_twist_square Z r W,div_self (pow_ne_zero 2 nz)]
  have either : s = 1 ∨ s = -1 := sq_eq_one_iff.mp sq
  have fix : σ s = s := by rcases either with eq | eq <;> simp [eq]
  obtain ⟨v,nv,eval⟩ := transfer
  have tB : t B.1 = 1 := inducedUnitSupport_twist p r (centerBraidingTwist_induced p) _ B.2
  have tJB : t (J B.1) = -1 := by
    have v := twist_translate_of_negative_involution p hs Z.obj Z.square Z.dimension Z.twist B.1 B.2 nv (eval Z.obj.1)
    simpa [t,r,pivotalCharacter_of,Z.dimension] using v
  have JJ : J (J W) = W := J.symm_apply_apply W
  have both := twist_mul_sMatrix_orderTwo r Z.obj Z.square B.1 (J W)
  change t (J B.1) * t (J (J W)) * r.sMatrix ℂ (J B.1) (J (J W)) =
    t B.1 * t (J W) * r.sMatrix ℂ B.1 (J W) at both
  rw [JJ,tJB,tB] at both
  have entry : r.sMatrix ℂ (J B.1) W = -s * r.sMatrix ℂ B.1 (J W) := by
    apply mul_left_cancel₀ nz
    change t W * _ = t W * (-(t (J W) / t W) * _)
    field_simp [nz] at *
    linear_combination -both
  have orig := galois_vacuum_entry_dual p hs σ ⟨v,nv,eval⟩ dim (J W)
  change r.sMatrix ℂ B.1 (J W) / D = σ (pivotalDimension ℂ p (J W).rep.1 / D) at orig
  have negdim : pivotalDimension ℂ p (J W).rep.1 = -pivotalDimension ℂ p W.rep.1 :=
    sign_dimension Z W
  refine ⟨either,?_⟩
  rw [entry,mul_div_assoc,orig,negdim,neg_div,map_neg,neg_mul_neg,mul_div_assoc,map_mul,fix]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    [IsFusionCategory ℂ (Center C)] in
/-- The two labels are a central constituent and its translate by the central sign. -/
def signLabel {I : Type*} (X : I → SimpleClass (Center C)) (b : Bool × I) :
    SimpleClass (Center C) :=
  if b.1 then tensorSimplePerm Z.obj Z.square (X b.2) else X b.2

include hs in
omit [IsFusionCategory ℂ (Center C)] in
theorem signLabel_injective {I : Type*} (X : I ↪ ↥(inducedUnitSupport (C := C)))
    (χ : I → GrothendieckRing C →+* ℂ)
    (dim : ∀ i, pivotalDimension ℂ p (X i).1.rep.1 =
      (∑ t : SimpleClass C, pivotalDimension ℂ p t.rep^2) / dualCodegree (χ i)) :
    Function.Injective (signLabel Z fun i => (X i).1) := by
  let J := tensorSimplePerm Z.obj Z.square
  let := FusionCategory.ofExisting ℂ C
  have pos i := dualCodegree_positive (χ i)
  have nz i : dualCodegree (χ i) ≠ 0 := fun h => by simpa [h] using pos i
  have apart i j : (X i).1 ≠ J (X j).1 := by
    intro eq
    have opposite := sign_dimension Z (X j).1
    change pivotalDimension ℂ p (J (X j).1).rep.1 = _ at opposite
    rw [← eq,dim,dim] at opposite
    field_simp [nz] at opposite
    rw [← mul_neg] at opposite
    have d := sphericalGlobalDimension_ne_zero p hs
    have neg := congrArg Complex.re (mul_left_cancel₀ d opposite)
    simp only [Complex.neg_re] at neg
    linarith only [pos i,pos j,neg]
  rintro ⟨t,i⟩ ⟨u,j⟩ eq
  cases t <;> cases u
  · exact Prod.ext rfl (X.injective (Subtype.ext eq))
  · exact False.elim (apart i j eq)
  · exact False.elim (apart j i eq.symm)
  · exact Prod.ext rfl (X.injective (Subtype.ext (J.injective eq)))

/-- The two twists on a character line and its translate are the trivial
twist and the value of the central involution. -/
theorem transfer_twists {X : ↥(inducedUnitSupport (C := C))} {f : GrothendieckRing C →+* ℂ}
    (hf : HasTransferCharacter p X.1.rep f) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let J := tensorSimplePerm Z.obj Z.square
    twistScalar ℂ r X.1 = 1 ∧ twistScalar ℂ r (J X.1) = f (GrothendieckRing.of Z.obj.1) := by
  intro r J
  obtain ⟨v,nv,eval⟩ := hf
  exact ⟨inducedUnitSupport_twist p r (centerBraidingTwist_induced p) _ X.2,
    twist_translate_of_negative_involution p hs Z.obj Z.square Z.dimension Z.twist X.1 X.2 nv (eval _)⟩

/-- The four entries indexed by a character, a conjugate of the vacuum,
and the central-sign translates of both. The normalization is the global
dimension of the spherical cover and the sign is the character on ε. -/
theorem exists_galois_sign_blocks {G I : Type*} (σ : G → ℂ ≃+* ℂ)
    (distinct : Function.Injective fun g => (σ g).toRingHom.comp (pivotalCharacter p))
    (χ : I → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep^2
    let J := tensorSimplePerm Z.obj Z.square
    ∃ (B : G ↪ ↥(inducedUnitSupport (C := C))) (A : I ↪ ↥(inducedUnitSupport (C := C))),
      Function.Injective (signLabel Z fun g => (B g).1) ∧
      Function.Injective (signLabel Z fun i => (A i).1) ∧
      (∀ g W, (r.sMatrix ℂ (B g).1 W / D = σ g (pivotalDimension ℂ p W.rep.1 / D)) ∧
        (let s := twistScalar ℂ r (J W) / twistScalar ℂ r W
         (s=1 ∨ s= -1) ∧ r.sMatrix ℂ (J (B g).1) W / D = σ g (s * pivotalDimension ℂ p W.rep.1 / D))) ∧
      (∀ g, twistScalar ℂ r (B g).1 = 1 ∧ twistScalar ℂ r (J (B g).1) = -1) ∧
      (∀ i, twistScalar ℂ r (A i).1 = 1 ∧
        twistScalar ℂ r (J (A i).1) = χ i (GrothendieckRing.of Z.obj.1)) ∧
      ∀ g i, let c := (σ g (dualCodegree (χ i)))⁻¹
        let ε := χ i (GrothendieckRing.of Z.obj.1)
        r.sMatrix ℂ (B g).1 (A i).1 / D = c ∧
        r.sMatrix ℂ (B g).1 (J (A i).1) / D = -c ∧
        r.sMatrix ℂ (J (B g).1) (A i).1 / D = ε * c ∧
        r.sMatrix ℂ (J (B g).1) (J (A i).1) / D = -(ε * c) := by
  intro r D J
  let := FusionCategory.ofExisting ℂ C
  let ψ g := (σ g).toRingHom.comp (pivotalCharacter p)
  have h := hs
  obtain ⟨B,hB⟩ := character_constituent_lines p h ψ distinct
  obtain ⟨A,hA⟩ := character_constituent_lines p h χ inj
  have signB g : ψ g (GrothendieckRing.of Z.obj.1) = -1 := by
    simp [ψ,pivotalCharacter_of,Z.dimension]
  have tb g := (transfer_twists hs Z (X := B g) (hB g).2.1)
  have ta i := (transfer_twists hs Z (X := A i) (hA i).2.1)
  refine ⟨B,A,signLabel_injective hs Z B ψ (fun g => (hB g).1),
    signLabel_injective hs Z A χ (fun i => (hA i).1),fun g W =>
      ⟨galois_vacuum_entry_dual p h (σ g) (hB g).2.1 (hB g).1 W,
       galois_translated_vacuum_row hs Z (σ g) (hB g).2.1 (hB g).1 W⟩,
    fun g => ⟨(tb g).1,(tb g).2.trans (signB g)⟩,ta,fun g i => ?_⟩
  dsimp only
  have ab : r.sMatrix ℂ (B g).1 (A i).1 / D = (σ g (dualCodegree (χ i)))⁻¹ := by
    rw [galois_vacuum_entry_dual p h (σ g) (hB g).2.1 (hB g).1, (hA i).1]
    change σ g (D / dualCodegree (χ i) / D) = _
    have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero p h
    simp [div_eq_mul_inv,D,nz,mul_comm]
  have lower := sMatrix_sign_column hs Z (hA i).2.1 (B g).1
  change r.sMatrix ℂ (A i).1 (J (B g).1) = χ i (GrothendieckRing.of Z.obj.1) *
    r.sMatrix ℂ (A i).1 (B g).1 at lower
  rw [sMatrix_swap r (A i).1 (J (B g).1),sMatrix_swap r (A i).1 (B g).1] at lower
  have cross := twist_mul_sMatrix_orderTwo r Z.obj Z.square (B g).1 (A i).1
  change twistScalar ℂ r (J (B g).1) * twistScalar ℂ r (J (A i).1) * _ = _ at cross
  rw [(tb g).2,signB,(ta i).2,(tb g).1,(ta i).1] at cross
  simp only [neg_one_mul,one_mul] at cross
  have last := congrArg (fun z => -χ i (GrothendieckRing.of Z.obj.1) * z) cross
  rw [← mul_assoc,neg_mul_neg,← sq,signValue_sq Z,one_mul] at last
  refine ⟨ab,?_,?_,?_⟩
  · have upper := sMatrix_sign_column hs Z (hB g).2.1 (A i).1
    change r.sMatrix ℂ (B g).1 (J (A i).1) = ψ g (GrothendieckRing.of Z.obj.1) * _ at upper
    rw [upper,signB,neg_one_mul,neg_div,ab]
  · rw [lower,mul_div_assoc,ab]
  · rw [last,mul_div_assoc,ab,neg_mul]


end NegativeCentralInvolution
end CatLib.FusionCenter
