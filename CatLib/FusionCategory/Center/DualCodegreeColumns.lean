/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:01:44 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferMonodromy
public import CatLib.FusionCategory.Center.CharacterConstituents

/-! # Simultaneous Galois columns with arbitrary simple duality -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.FusionCenter
open CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- A spherical pivotal character has its global dimension as formal codegree
after every Galois conjugation, including when simples occur in dual pairs. -/
theorem dualCodegree_conjugate_pivotal (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃+* ℂ) :
    dualCodegree (σ.toRingHom.comp (pivotalCharacter p)) =
      σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2) := by
  let ψ := σ.toRingHom.comp (pivotalCharacter p)
  have dual (i : SimpleClass C) : ψ (GrothendieckRing.of (i.repᘁ : C)) = ψ (GrothendieckRing.of i.rep) := by
    apply congrArg σ
    simp only [pivotalCharacter_of]
    exact congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs i.rep).symm
  change dualCodegree ψ = _
  simp only [dualCodegree,dual,sq,map_sum,map_mul]
  simp [ψ]

/-- All one-dimensional characters evaluate on the same induced-unit
constituent as their formal codegree divided by its conjugate. The formal
codegree uses duals, so complex characters are allowed. -/
theorem exists_galois_dualCodegree_column (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃+* ℂ) :
    ∃ b : ↥(inducedUnitSupport (C := C)),
      HasTransferCharacter p b.1.rep (σ.toRingHom.comp (pivotalCharacter p)) ∧
      ∀ χ : GrothendieckRing C →+* ℂ,
        χ (GrothendieckRing.of b.1.rep.1) = dualCodegree χ / σ (dualCodegree χ) := by
  let := FusionCategory.ofExisting ℂ C
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let ψ := σ.toRingHom.comp (pivotalCharacter p)
  have row (χ : GrothendieckRing C →+* ℂ) : ∃ a : ↥(inducedUnitSupport (C := C)),
      pivotalDimension ℂ p a.1.rep.1 = D / dualCodegree χ ∧ HasTransferCharacter p a.1.rep χ := by
    obtain ⟨b,hb⟩ := character_constituent_lines p hs (fun _ : Unit => χ) (fun _ _ _ => Subsingleton.elim ..)
    exact ⟨b (), (hb ()).1, (hb ()).2.1⟩
  obtain ⟨b,db,hb⟩ := row ψ
  refine ⟨b,hb,fun χ => ?_⟩
  obtain ⟨a,da,f,nf,ef⟩ := row χ
  obtain ⟨g,ng,eg⟩ := hb
  have eq := transfer_evaluation_symmetry p a.1.rep b.1.rep nf ng (ef b.1.rep.1) (eg a.1.rep.1)
  have nD : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  have nfχ : dualCodegree χ ≠ 0 := fun z => (dualCodegree_positive χ).ne' (congrArg Complex.re z)
  change _ * _ = σ ((pivotalCharacter p) (GrothendieckRing.of a.1.rep.1)) * _ at eq
  rw [pivotalCharacter_of,db,da,show dualCodegree ψ = σ D from dualCodegree_conjugate_pivotal p hs σ,map_div₀] at eq
  field_simp [nD,nfχ] at eq ⊢
  exact eq

/-- The Galois constituent has dimension the global dimension divided by
its conjugate, simultaneously with the evaluations on all characters. -/
theorem exists_galois_dualCodegree_column_dimension (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃+* ℂ) :
    let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
    ∃ b : ↥(inducedUnitSupport (C := C)),
      pivotalDimension ℂ p b.1.rep.1 = D / σ D ∧
      HasTransferCharacter p b.1.rep (σ.toRingHom.comp (pivotalCharacter p)) ∧
      ∀ χ : GrothendieckRing C →+* ℂ,
        χ (GrothendieckRing.of b.1.rep.1) = dualCodegree χ / σ (dualCodegree χ) := by
  intro D
  obtain ⟨b,transfer,col⟩ := exists_galois_dualCodegree_column p hs σ
  have cg : dualCodegree (pivotalCharacter p) = D := by
    simpa using dualCodegree_conjugate_pivotal p hs (RingEquiv.refl ℂ)
  exact ⟨b,by simpa only [pivotalCharacter_of,cg] using col (pivotalCharacter p),transfer,col⟩

end CatLib.InducedUnit
