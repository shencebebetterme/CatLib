/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:15:10 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedPartialCharacters
public import CatLib.FusionCategory.Center.TransferMonodromy

/-! # Simultaneous Galois columns of the induced unit

The constituent of the Galois conjugate of the dimension character gives
a single object whose evaluations under all characters are the corresponding
formal codegree ratios.
-/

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

/-- Each character labels a simple in the induced unit with the specified
dimension and transfer action. -/
theorem exists_transfer_constituent (p : PivotalStructure C) (hs : p.IsSpherical)
    (sd : SelfDualSimples C) (χ : GrothendieckRing C →+* ℂ) :
    ∃ b : ↥(inducedUnitSupport (C := C)),
      pivotalDimension ℂ p b.1.rep.1 =
        (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / codegree χ ∧
      HasTransferCharacter p b.1.rep χ := by
  obtain ⟨b, h⟩ := constituents_with_transfer_of_selfDual_characters p hs sd (fun _ : Unit => χ)
    (fun _ _ _ => Subsingleton.elim ..)
  exact ⟨b (), h ()⟩

/-- For each Galois conjugate of the pivotal character there is one simple
constituent of the induced unit on whose restriction every Grothendieck-ring
character evaluates to the ratio of its formal codegree to its conjugate. -/
theorem exists_galois_column (p : PivotalStructure C) (hs : p.IsSpherical)
    (sd : SelfDualSimples C) (σ : ℂ ≃+* ℂ) :
    ∃ b : ↥(inducedUnitSupport (C := C)),
      HasTransferCharacter p b.1.rep (σ.toRingHom.comp (pivotalCharacter p)) ∧
      ∀ χ : GrothendieckRing C →+* ℂ,
        χ (GrothendieckRing.of b.1.rep.1) = codegree χ / σ (codegree χ) := by
  classical
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let ψ := σ.toRingHom.comp (pivotalCharacter p)
  have ψd : codegree ψ = σ D := by simp [D, ψ, codegree]
  have nD : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  obtain ⟨b, db, hb⟩ := exists_transfer_constituent p hs sd ψ
  refine ⟨b, hb, fun χ => ?_⟩
  obtain ⟨a, da, ha⟩ := exists_transfer_constituent p hs sd χ
  obtain ⟨f, nf, ef⟩ := ha
  obtain ⟨g, ng, eg⟩ := hb
  have eq := transfer_evaluation_symmetry p a.1.rep b.1.rep nf ng (ef b.1.rep.1) (eg a.1.rep.1)
  have dual (i : SimpleClass C) : χ (GrothendieckRing.of (i.repᘁ : C)) =
      χ (GrothendieckRing.of i.rep) := congrArg χ (GrothendieckRing.of_iso (sd i).some.symm)
  have nfχ : codegree χ ≠ 0 := fun z => (codegree_positive χ dual).1.ne' (congrArg Complex.re z)
  change pivotalDimension ℂ p b.1.rep.1 = D / codegree ψ at db
  change pivotalDimension ℂ p a.1.rep.1 = D / codegree χ at da
  change _ * _ = σ ((pivotalCharacter p) (GrothendieckRing.of a.1.rep.1)) * _ at eq
  rw [pivotalCharacter_of, db, da, ψd, map_div₀] at eq
  field_simp [nD, nfχ] at eq ⊢
  exact eq

end CatLib.InducedUnit
