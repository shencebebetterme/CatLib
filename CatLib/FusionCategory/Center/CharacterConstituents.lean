/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:52:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.PrimitiveCharacter
public import CatLib.FusionCategory.Dimension.CharacterDNumber
public import CatLib.NumberTheory.TotalPositivity

/-! # Distinct character constituents of the induced unit -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Any family of distinct one-dimensional characters embeds in the simple
constituents of the induced unit. This counts repeated formal codegrees
with their full multiplicity, including nonreal conjugate characters. -/
private theorem conjugate_character_lines {ι : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep))
    (nz : ∀ i, dualCodegree (χ i) ≠ 0) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C:=C)), ∀ i,
      pivotalDimension ℂ p (b i).1.rep.1 =
        (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep^2)/dualCodegree (χ i) ∧
      HasTransferCharacter p (b i).1.rep ((starRingEnd ℂ).comp (χ i)) ∧
      Module.finrank ℂ ((b i).1.rep ⟶ centralInductionObj ℂ (𝟙_ C)) = 1 := by
  let := FusionCategory.ofExisting ℂ C
  let ξ (i : ι) := (starRingEnd ℂ).comp (χ i)
  choose A sa lines dim using fun i =>
    primitive_character_eigenline p hs (χ i) (ξ i) (character_dual_eq_conjugate (χ i)) (nz i)
  let (i : ι) : Simple (A i) := sa i
  choose s ns eig line using lines
  let B (i : ι) := SimpleClass.of (A i)
  let e (i : ι) : (B i).rep ≅ A i := SimpleClass.repOfIso (A i)
  have occurs (i) : B i ∈ inducedUnitSupport := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨(e i).hom ≫ s i,by simpa using ns i⟩).ne'⟩
  have inj : Function.Injective B := by
    intro i j eq
    by_contra ne
    obtain ⟨l,diff⟩ := sep i j ne
    obtain ⟨v⟩ : Nonempty (A i ≅ A j) := SimpleClass.of_eq_iff.mp eq
    let f := v.hom ≫ s j
    have nf : f≠0 := by simpa [f] using ns j
    obtain ⟨c,hc⟩ := line i f
    have left : f ≫ transferEnd ℂ p l.rep = ξ i (GrothendieckRing.of l.rep) • f := by
      rw [hc,Linear.smul_comp,eig,smul_comm]
    have right : f ≫ transferEnd ℂ p l.rep = ξ j (GrothendieckRing.of l.rep) • f := by
      dsimp only [f]; rw [Category.assoc,eig,Linear.comp_smul]
    exact diff ((starRingEnd ℂ).injective (smul_left_injective ℂ nf (left.symm.trans right)))
  refine ⟨⟨fun i => ⟨B i,occurs i⟩,fun i j h => inj (congrArg Subtype.val h)⟩,fun i => ?_⟩
  refine ⟨(congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
    (pivotalDimension_iso p ((Center.forget C).mapIso (e i)))).trans (dim i),?_,?_⟩
  · refine transferCharacter_of_eigenline p _ ((e i).hom ≫ s i) (by simpa using ns i) (fun l => ?_)
    rw [Category.assoc,eig,Linear.comp_smul]
  · apply (finrank_eq_one_iff_of_nonzero' ((e i).hom ≫ s i) (by simpa using ns i)).mpr
    intro f
    obtain ⟨c,hc⟩ := line i ((e i).inv ≫ f)
    exact ⟨c, by simpa [Linear.comp_smul] using (e i).hom ≫= hc.symm⟩

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- The full dual pairing agrees with the sum of squared absolute values. -/
theorem dualCodegree_eq_sum_normSq (χ : GrothendieckRing C →+* ℂ) :
    dualCodegree χ = ((∑ i : SimpleClass C, Complex.normSq (χ (GrothendieckRing.of i.rep)) : ℝ) : ℂ) := by
  simp [dualCodegree,character_dual_eq_conjugate,Complex.mul_conj]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- The dual trace pairing of a complex character is positive. -/
theorem dualCodegree_positive (χ : GrothendieckRing C →+* ℂ) : 0 < (dualCodegree χ).re := by
  rw [dualCodegree_eq_sum_normSq,Complex.ofReal_re]
  apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
  refine ⟨fusionUnitClass ℂ,Finset.mem_univ _,?_⟩
  rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
  norm_num

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- Every embedding of the algebraic numbers sends the full dual character
codegree to a strictly positive real number. -/
theorem dualCodegree_totallyPositive (χ : GrothendieckRing C →+* ℂ) :
    IsTotallyPositiveAlgebraic (dualCodegree χ) := by
  let K := algebraicClosure ℚ ℂ
  let ξ : GrothendieckRing C →+* K := χ.codRestrict K fun a =>
    mem_algebraicClosure_iff'.mpr ((grothendieck_character_isIntegral χ a).tower_top (A := ℚ))
  let x : K := ∑ i : SimpleClass C, ξ (GrothendieckRing.of i.rep) * ξ (GrothendieckRing.of (i.repᘁ : C))
  have val : (x : ℂ) = dualCodegree χ := by simp [x,ξ,dualCodegree]
  refine ⟨val ▸ x.property,fun σ => ?_⟩
  let ψ := σ.toRingHom.comp ξ
  have conjugate : σ x = dualCodegree ψ := by
    dsimp only [x,dualCodegree,ψ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_mul σ _ _
  refine ⟨(dualCodegree ψ).re,dualCodegree_positive ψ,?_⟩
  have real : dualCodegree ψ = ((dualCodegree ψ).re : ℂ) := by rw [dualCodegree_eq_sum_normSq,Complex.ofReal_re]
  exact (congrArg σ (Subtype.ext val.symm)).trans (conjugate.trans real)

/-- Distinct transfer characters label simultaneous multiplicity-one
summands. Their central dimensions use the full pairing with the dual. -/
theorem character_constituent_lines {ι : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : ι → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C := C)), ∀ i,
      pivotalDimension ℂ p (b i).1.rep.1 =
        (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep^2) / dualCodegree (χ i) ∧
      HasTransferCharacter p (b i).1.rep (χ i) ∧
      Module.finrank ℂ ((b i).1.rep ⟶ centralInductionObj ℂ (𝟙_ C)) = 1 := by
  let ψ i := (starRingEnd ℂ).comp (χ i)
  have inv i : (starRingEnd ℂ).comp (ψ i) = χ i := by ext x; simp [ψ]
  have eq i : dualCodegree (ψ i) = dualCodegree (χ i) := by
    simp [dualCodegree,ψ,character_dual_eq_conjugate,mul_comm]
  have nz i : dualCodegree (ψ i) ≠ 0 := fun z =>
    (dualCodegree_positive (ψ i)).ne' (congrArg Complex.re z)
  have sep i j (ne : i ≠ j) : ∃ l : SimpleClass C, ψ i (GrothendieckRing.of l.rep) ≠ ψ j (GrothendieckRing.of l.rep) := by
    by_contra! agree
    apply ne (inj ?_)
    have linear : (χ i).toIntAlgHom.toLinearMap = (χ j).toIntAlgHom.toLinearMap := by
      apply (simpleBasis (C := C) ℂ).ext
      intro l
      rw [simpleBasis_apply]
      exact (starRingEnd ℂ).injective (agree l)
    exact RingHom.ext fun x => DFunLike.congr_fun linear x
  obtain ⟨b,hb⟩ := conjugate_character_lines p hs ψ sep nz
  exact ⟨b,fun i => by simpa only [eq,inv] using hb i⟩

/-- Any family of distinct one-dimensional characters embeds in the simple
constituents of the induced unit. This counts repeated formal codegrees
with their full multiplicity, including nonreal conjugate characters. -/
theorem character_constituents {ι : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep))
    (nz : ∀ i, dualCodegree (χ i) ≠ 0) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C:=C)), ∀ i,
      pivotalDimension ℂ p (b i).1.rep.1 =
        (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep^2)/dualCodegree (χ i) := by
  obtain ⟨b,hb⟩ := conjugate_character_lines p hs χ sep nz
  exact ⟨b,fun i => (hb i).1⟩

/-- At a chosen embedding the same character list gives central simple
dimensions equal to the image of the global dimension divided by the
listed formal codegrees. -/
theorem character_constituents_at {ι : Type*} (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep))
    (nz : ∀ i, dualCodegree (χ i) ≠ 0) :
    ∃ b : ι ↪ ↥(inducedUnitSupport (C:=C)), ∀ i,
      σ (pivotalDimension ℂ p (b i).1.rep.1) =
        σ (∑ j : SimpleClass C, pivotalDimension ℂ p j.rep^2)/dualCodegree (χ i) := by
  let ξ (i : ι) := σ.symm.toRingEquiv.toRingHom.comp (χ i)
  have code (i) : dualCodegree (ξ i) = σ.symm (dualCodegree (χ i)) := by
    simp [ξ,dualCodegree]
  obtain ⟨b,hb⟩ := character_constituents p hs ξ (fun i j ne => by
    obtain ⟨l,diff⟩ := sep i j ne
    exact ⟨l,fun e => diff (σ.symm.injective e)⟩) (fun i => by simpa only [code,map_ne_zero] using nz i)
  refine ⟨b,fun i => ?_⟩
  rw [hb,code,map_div₀,σ.apply_symm_apply]

end CatLib.InducedUnit
