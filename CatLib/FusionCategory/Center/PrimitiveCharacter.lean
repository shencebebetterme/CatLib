/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:28:45 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedUnitCharacters

/-! # The primitive idempotent of a one-dimensional character

The transfer basis spans the entire endomorphism algebra of the induced
unit. A normalized character sum therefore generates a one-dimensional
ideal, even when that endomorphism algebra is noncommutative. Its split
image is a simple central object.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open FusionCenter CharacterProjector
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)]

/-- The image of the character projector is simple and realizes the
character on the dual labels. Its dimension is the formal-codegree quotient. -/
theorem primitive_character_eigenline (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ ξ : GrothendieckRing C →+* ℂ)
    (dual : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = ξ (GrothendieckRing.of i.rep))
    (nz : dualCodegree χ ≠ 0) :
    ∃ Z : Center C, Simple Z ∧
      (∃ s : Z ⟶ centralInductionObj ℂ (𝟙_ C), s ≠ 0 ∧
        (∀ i : SimpleClass C, s ≫ transferEnd ℂ p i.rep = ξ (GrothendieckRing.of i.rep) • s) ∧
        ∀ f : Z ⟶ centralInductionObj ℂ (𝟙_ C), ∃ c : ℂ, f=c • s) ∧
      pivotalDimension ℂ p Z.1 =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / dualCodegree χ := by
  classical
  let U := centralInductionObj (C := C) ℂ (𝟙_ C)
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let P : U ⟶ U := (dualCodegree χ)⁻¹ • transferSum p χ
  have eigen (i : SimpleClass C) : P ≫ transferEnd ℂ p i.rep = ξ (GrothendieckRing.of i.rep) • P := by
    dsimp only [P]
    rw [Linear.smul_comp, transferSum_comp_dual, dual, smul_comm]
  have idem : P ≫ P = P := by
    dsimp only [P]
    rw [Linear.smul_comp, Linear.comp_smul, transferSum_square_dual, smul_smul, smul_smul]
    congr 1
    field_simp
  have tr : underlyingPivotalTrace ℂ p U P = D / dualCodegree χ := by
    dsimp only [P]
    rw [map_smul, transferSum_trace p χ hs, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  have np : P ≠ 0 := by
    intro h
    rw [h, map_zero] at tr
    exact div_ne_zero (sphericalGlobalDimension_ne_zero p hs) nz tr.symm
  let T := transferBasis p
  have line (a : U ⟶ U) : ∃ c : ℂ, P ≫ a = c • P := by
    refine ⟨∑ i, (T.repr a i) * ξ (GrothendieckRing.of i.rep), ?_⟩
    conv_lhs => rw [← T.sum_repr a]
    simp only [Preadditive.comp_sum, Linear.comp_smul, T, transferBasis_apply, eigen, smul_smul, Finset.sum_smul]
  obtain ⟨Z, s, t, st, ts⟩ := IsIdempotentComplete.idempotents_split U P idem
  have ns : s ≠ 0 := by intro z; exact np (by rw [← ts, z, comp_zero])
  have fixed : s ≫ P = s := by rw [← ts, ← Category.assoc, st, Category.id_comp]
  have simple : Simple Z := by
    apply (IsMultifusionCategory.semisimple (k := ℂ) Z).simple_of_scalar_end ℂ
    have idz : 𝟙 Z ≠ 0 := fun h => ns (by simpa using congrArg (· ≫ s) h)
    let : Nontrivial (End Z) := ⟨1,0,fun h => idz (congrArg End.asHom h)⟩
    refine ⟨(algebraMap ℂ (End Z)).injective, fun a => ?_⟩
    obtain ⟨c,hc⟩ := line (t ≫ a.asHom ≫ s)
    refine ⟨c,End.ext ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    change c • 𝟙 Z = a.asHom
    have h := congrArg (fun k => s ≫ k ≫ t) hc
    simp only [← Category.assoc, fixed, st, Linear.comp_smul, Linear.smul_comp, Category.id_comp] at h
    simpa only [Category.assoc, st, Category.comp_id] using h.symm
  have eigenS (i : SimpleClass C) : s ≫ transferEnd ℂ p i.rep = ξ (GrothendieckRing.of i.rep) • s := by
    calc
      _ = s ≫ (P ≫ transferEnd ℂ p i.rep) := by rw [← Category.assoc, fixed]
      _ = _ := by rw [eigen, Linear.comp_smul, fixed]
  refine ⟨Z,simple,⟨s, ns, eigenS, ?_⟩, ?_⟩
  · intro f
    obtain ⟨c,h⟩ := line (t ≫ f)
    refine ⟨c,?_⟩
    simpa only [← Category.assoc,fixed,st,Category.id_comp,Linear.comp_smul] using congrArg (s ≫ ·) h
  apply Eq.trans _ tr
  symm
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  change leftQuantumTrace (P.f ≫ p.iso.hom.app U.1) = p.dim Z.1
  rw [← ts, Center.comp_f, Category.assoc, leftQuantumTrace_cyclic]
  have hn : t.f ≫ p.iso.hom.app Z.1 = p.iso.hom.app U.1 ≫ (doubleDual C).map t.f :=
    p.iso.hom.naturality t.f
  rw [Category.assoc, ← hn, ← Category.assoc, ← Center.comp_f, st, Center.id_f, Category.id_comp]
  rfl

/-- The transfer eigenline is a character on the underlying central simple. -/
theorem primitive_character_constituent (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ ξ : GrothendieckRing C →+* ℂ)
    (dual : ∀ i : SimpleClass C, χ (GrothendieckRing.of (i.repᘁ : C)) = ξ (GrothendieckRing.of i.rep))
    (nz : dualCodegree χ ≠ 0) :
    ∃ Z : Center C, Simple Z ∧ HasTransferCharacter p Z ξ ∧ pivotalDimension ℂ p Z.1 =
      (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / dualCodegree χ := by
  obtain ⟨Z,simple,⟨s,ns,eigen,_⟩,dim⟩ := primitive_character_eigenline p hs χ ξ dual nz
  exact ⟨Z,simple,transferCharacter_of_eigenline p ξ s ns eigen,dim⟩

end CatLib.InducedUnit
