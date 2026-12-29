/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:43:38 +08:00
-/
module

public import CatLib.FusionCategory.Center.GaloisColumns
public import CatLib.FusionCategory.Center.CharacterConstituents
public import CatLib.FusionCategory.Center.InductionMarkovTrace
public import CatLib.FusionCategory.Center.RibbonCenter

/-! # Galois conjugates of the vacuum row of the spherical center

The trace and central induction determine whole rows of the categorical
S-matrix. In particular, the entries where a conjugate vacuum row meets
an induced character column are the reciprocal conjugates of its codegree.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
  [IsFusionCategory ℂ (Center C)]

/-- In the ribbon center the categorical Hopf-link entry is the pivotal trace
of the monodromy loop in the underlying category. -/
theorem sMatrix_eq_loopTrace (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) (i j : SimpleClass (Center C)) :
    r.sMatrix ℂ i j = underlyingPivotalTrace ℂ p i.rep (monodromyLoop p i.rep j.rep) := by
  rw [r.sMatrix_apply ℂ]
  change ribbonTrace ℂ r _ (doubleBraiding _ _).hom = _
  rw [InductionTrace.ribbonTrace_eq_underlying p r ht]
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  change leftQuantumTrace (_ ≫ _) = leftQuantumTrace ((monodromyLoop p i.rep j.rep).f ≫ _)
  rw [monodromyLoop_underlying]
  exact trace_partial_right p _

/-- The character of a transfer eigenfunctional computes the entire row on
all central simples, including those outside the induced unit. -/
theorem sMatrix_eq_transfer_character (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) {i : SimpleClass (Center C)}
    {χ : GrothendieckRing C →+* ℂ} (h : HasTransferCharacter p i.rep χ) (j : SimpleClass (Center C)) :
    r.sMatrix ℂ i j = χ (GrothendieckRing.of j.rep.1) * pivotalDimension ℂ p i.rep.1 := by
  obtain ⟨f, nf, hf⟩ := h
  rw [sMatrix_eq_loopTrace p r ht, monodromyLoop_eq_eigenvalue p i.rep j.rep nf (hf _), map_smul]
  change _ * quantumDimension ℂ (𝟙 i.rep.1 ≫ _) = _
  rw [Category.id_comp]
  rfl

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]

omit [Fintype (SimpleClass (Center C))] in
/-- For a conjugate of the pivotal character, dividing its transfer row by the
spherical dimension sends each vacuum coordinate through that conjugation. -/
theorem galois_vacuum_entry (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃+* ℂ) {b : SimpleClass (Center C)}
    (transfer : HasTransferCharacter p b.rep (σ.toRingHom.comp (pivotalCharacter p)))
    (dim : pivotalDimension ℂ p b.rep.1 = (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2) /
      codegree (σ.toRingHom.comp (pivotalCharacter p))) (j : SimpleClass (Center C)) :
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2
    (ribbonCenterOfSpherical ℂ p hs).sMatrix ℂ b j / D = σ (pivotalDimension ℂ p j.rep.1 / D) := by
  intro D
  have cg : codegree (σ.toRingHom.comp (pivotalCharacter p)) = σ D := by simp [codegree,D]
  rw [sMatrix_eq_transfer_character p _ (centerBraidingTwist_induced p) transfer,dim,cg,map_div₀]
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,pivotalCharacter_of]
  change σ (pivotalDimension ℂ p j.rep.1) * (D / σ D) / D = _
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  field_simp [nz]

omit [Fintype (SimpleClass (Center C))] in
/-- The normalized Hopf row of a specified transfer constituent. -/
theorem normalizedTransferCharacter (p : PivotalStructure C) (hs : p.IsSpherical)
    {b : SimpleClass (Center C)} {χ : GrothendieckRing C →+* ℂ}
    (dim : pivotalDimension ℂ p b.rep.1 =
      (∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2) / dualCodegree χ)
    (transfer : HasTransferCharacter p b.rep χ) (W : SimpleClass (Center C)) :
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2
    (ribbonCenterOfSpherical ℂ p hs).sMatrix ℂ b W / D =
      χ (GrothendieckRing.of W.rep.1) / dualCodegree χ := by
  intro D
  rw [sMatrix_eq_transfer_character p _ (centerBraidingTwist_induced p) transfer,dim]
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  change _ * (D / _) / D = _
  field_simp [nz]

/-- The transfer constituents have twist one, occur once, and have
normalized Hopf-link row given by the character divided by its codegree. -/
theorem characterModularRows {ι : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : ι → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2
    ∃ b : ι ↪ ↥(inducedUnitSupport (C := C)), ∀ i,
      twistScalar ℂ r (b i).1 = 1 ∧
      Module.finrank ℂ ((b i).1.rep ⟶ centralInductionObj ℂ (𝟙_ C)) = 1 ∧
      ∀ W, r.sMatrix ℂ (b i).1 W / D = χ i (GrothendieckRing.of W.rep.1) / dualCodegree (χ i) := by
  let := FusionCategory.ofExisting ℂ C
  intro r D
  obtain ⟨b,hb⟩ := character_constituent_lines p hs χ inj
  exact ⟨b, fun i => ⟨inducedUnitSupport_twist p r (centerBraidingTwist_induced p) _ (b i).2,
    (hb i).2.2,normalizedTransferCharacter p hs (hb i).1 (hb i).2.1⟩⟩

/-- The twist-fixed rows for distinct conjugates of the dimension character
are distinct. Their normalized entries in every column are the conjugates of
the normalized vacuum entries. -/
theorem galoisVacuumRows {G : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : G → ℂ ≃+* ℂ)
    (distinct : Function.Injective fun g => (σ g).toRingHom.comp (pivotalCharacter p)) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2
    ∃ B : G ↪ ↥(inducedUnitSupport (C := C)), ∀ g,
      twistScalar ℂ r (B g).1 = 1 ∧
      ∀ j : SimpleClass (Center C), r.sMatrix ℂ (B g).1 j / D =
        σ g (pivotalDimension ℂ p j.rep.1 / D) := by
  let := FusionCategory.ofExisting ℂ C
  intro r D
  let ψ g := (σ g).toRingHom.comp (pivotalCharacter p)
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  have dual g : dualCodegree (ψ g) = codegree (ψ g) := by
    have da (i : SimpleClass C) : ψ g (GrothendieckRing.of (i.repᘁ : C)) = ψ g (GrothendieckRing.of i.rep) := by
      simp only [ψ,RingHom.comp_apply,pivotalCharacter_of,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe]
      exact congrArg (σ g) (congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs i.rep).symm)
    simp [dualCodegree,codegree,da,pow_two]
  obtain ⟨B,hB⟩ := character_constituent_lines p hs ψ distinct
  refine ⟨B,fun g => ⟨inducedUnitSupport_twist p r ht _ (B g).2,fun j => ?_⟩⟩
  exact galois_vacuum_entry p hs (σ g) (hB g).2.1 ((hB g).1.trans (by rw [dual])) j

/-- The twist-fixed rows for distinct conjugates of the dimension character
are distinct. Their normalized entries in every column are the conjugates of
the normalized vacuum entries. -/
theorem exists_galois_vacuum_rows {G : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (_sd : SelfDualSimples C) (σ : G → ℂ ≃+* ℂ)
    (distinct : Function.Injective fun g => (σ g).toRingHom.comp (pivotalCharacter p)) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2
    ∃ B : G ↪ ↥(inducedUnitSupport (C := C)), ∀ g,
      twistScalar ℂ r (B g).1 = 1 ∧
      ∀ j : SimpleClass (Center C), r.sMatrix ℂ (B g).1 j / D =
        σ g (pivotalDimension ℂ p j.rep.1 / D) := galoisVacuumRows p hs σ distinct

/-- On any distinct family of induced character columns the normalized orbit
row is the reciprocal conjugate codegree. On the sphericalization the cover
codegree is twice the corresponding signed or ordinary quotient codegree. -/
theorem exists_galois_codegree_submatrix {G I : Type*}
    (p : PivotalStructure C) (hs : p.IsSpherical) (sd : SelfDualSimples C)
    (σ : G → ℂ ≃+* ℂ)
    (distinct : Function.Injective fun g => (σ g).toRingHom.comp (pivotalCharacter p))
    (χ : I → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2
    ∃ (B : G ↪ ↥(inducedUnitSupport (C := C))) (A : I ↪ ↥(inducedUnitSupport (C := C))),
      (∀ g, twistScalar ℂ r (B g).1 = 1) ∧ (∀ i, twistScalar ℂ r (A i).1 = 1) ∧
      ∀ g i, r.sMatrix ℂ (B g).1 (A i).1 / D = (σ g (codegree (χ i)))⁻¹ := by
  intro r D
  obtain ⟨B,hB⟩ := exists_galois_vacuum_rows p hs sd σ distinct
  obtain ⟨A,hA⟩ := constituents_with_transfer_of_selfDual_characters p hs sd χ inj
  refine ⟨B,A,fun g => (hB g).1,fun i =>
    inducedUnitSupport_twist p r (centerBraidingTwist_induced p) _ (A i).2,fun g i => ?_⟩
  rw [(hB g).2,(hA i).1]
  change σ g (D / codegree (χ i) / D) = _
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  simp [div_eq_mul_inv,D,nz,mul_comm]

/-- The Galois orbit versus formal-codegree submatrix for arbitrary simple duality. -/
theorem galoisCodegreeSubmatrix {G I : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : G → ℂ ≃+* ℂ) (distinct : Function.Injective fun g => (σ g).toRingHom.comp (pivotalCharacter p))
    (χ : I → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let D := ∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2
    ∃ (B : G ↪ ↥(inducedUnitSupport (C := C))) (A : I ↪ ↥(inducedUnitSupport (C := C))),
      (∀ g, twistScalar ℂ r (B g).1 = 1) ∧ (∀ i, twistScalar ℂ r (A i).1 = 1) ∧
      ∀ g i, r.sMatrix ℂ (B g).1 (A i).1 / D = (σ g (dualCodegree (χ i)))⁻¹ := by
  let := FusionCategory.ofExisting ℂ C
  intro r D
  obtain ⟨B,hB⟩ := galoisVacuumRows p hs σ distinct
  obtain ⟨A,hA⟩ := character_constituent_lines p hs χ inj
  refine ⟨B,A,fun g => (hB g).1,fun i =>
    inducedUnitSupport_twist p r (centerBraidingTwist_induced p) _ (A i).2,fun g i => ?_⟩
  rw [(hB g).2,(hA i).1]
  change σ g (D / dualCodegree (χ i) / D) = _
  have nz : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  simp [div_eq_mul_inv,nz,mul_comm]

end CatLib.InducedUnit
