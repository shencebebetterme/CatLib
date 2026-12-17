/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:42:58 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairRealComplement
public import CatLib.Classification.RankFour.DualPairCoordinates
public import CatLib.FusionCategory.Dimension.CharacterDNumber

/-! # The spherical dimension and positive character in the real two-row block -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.DualPairCover
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector
open PairForm
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C]

section
variable [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  (x : Fin 4 ≃ SimpleClass C) (P : PairForm)
  (tab : ∀ i j k, (categoryTable ℂ x i j k : ℤ)=P.table i j k)

include tab in
private theorem row_cast (i j k : Fin 4) : (categoryTable ℂ x i j k:ℂ)=P.table i j k := by
  rw [show (categoryTable ℂ x i j k:ℂ)=((categoryTable ℂ x i j k:ℤ):ℂ) by norm_cast,
    tab,PairForm.table,dualPairTable_intCast]
  simp

end

variable [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (x : Fin 4 ≃ SimpleClass C) (unit : x 0=fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i)=x (pairDual i)) (P : PairForm)
    (tab : ∀ i j k, (categoryTable ℂ x i j k : ℤ)=P.table i j k)

include unit dual tab in
theorem pivotal_real_coordinates (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∃ s : P.RealRow, ∀ i, pivotalDimension ℂ p (x i).rep = ![1,(s.v:ℂ),(s.w:ℂ),(s.w:ℂ)] i := by
  let d (i : Fin 4) := pivotalDimension ℂ p (x i).rep
  have hu : d 0=1 := by
    dsimp [d]; rw [unit]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have hd : d 3=d 2 := by
    have hh := (pivotalDimension_dual_conj p (x 2)).trans (sphericalDimension_real p hs _)
    simpa only [d,dual,show pairDual 2=3 by decide] using hh
  have values (i) : d i= ![1,d 1,d 2,d 2] i := by fin_cases i <;> first | exact hu | rfl | exact hd
  have mul : P.Row (d 1) (d 2) := by
    intro i j
    simp only [←values,← row_cast x P tab]
    dsimp only [d]
    simp only [←pivotalCharacter_of]
    rw [←map_mul,categoryTable_grothendieck_mul ℂ x]
    simp [zsmul_eq_mul]
  obtain ⟨row,v,w⟩ := P.real_row mul
  refine ⟨⟨_,_,row⟩,fun i => ?_⟩
  change d i= ![1,((d 1).re:ℂ),((d 2).re:ℂ),((d 2).re:ℂ)] i
  simpa only [v,w] using values i

include unit tab in
/-- The repeated nonreal codegree divides the spherical dimension, with
the quotient realized by a dimension in the original category. -/
theorem dimension_div_ordinary_repeated (p : PivotalStructure C) (hs : p.IsSpherical) :
    ∃ Y : C, (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2)/(P.g:ℂ)=pivotalDimension ℂ p Y := by
  obtain ⟨z,_,row,code⟩ := nonreal_character_pair P.associative
  let d : Fin 4 → ℂ := ![1,(P.c:ℂ)-P.d,z,star z]
  obtain ⟨χ,hχ⟩ := ModularDimension.character_of_table x d (by rw [←unit,x.symm_apply_apply];exact one_ne_zero) (by
    intro i j
    simpa only [row_cast x P tab] using row i j)
  have cd : dualCodegree χ=(P.g:ℂ) := by
    unfold dualCodegree
    rw [←x.sum_comp]
    have du (i) : χ (GrothendieckRing.of ((x i).repᘁ:C))=star (d i) := by
      rw [character_dual_eq_conjugate,hχ]
      rfl
    simpa only [hχ,du] using code
  have pg := P.g_ge
  have nz : dualCodegree χ≠0 := cd ▸ (by exact_mod_cast (show P.g≠0 by omega))
  simpa only [cd] using dual_quotient_is_dimension p hs χ nz

/-- If a Galois conjugate of the Perron codegree is distinct, the two
real rows are a single orbit, including every spherical dimension row. -/
theorem positive_embedding_of_moved (r s : P.RealRow) (τ : ℂ ≃ₐ[ℚ] ℂ)
    (move : τ (r.mass:ℂ)≠(r.mass:ℂ)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (s.v:ℂ)=(r.v:ℂ) ∧ σ (s.w:ℂ)=(r.w:ℂ) := by
  rcases r.equal_or_complementary s with h | h
  · exact ⟨AlgEquiv.refl,congrArg ((↑):ℝ→ℂ) h.1,congrArg ((↑):ℝ→ℂ) h.2⟩
  obtain ⟨hv,hw⟩ := (r.equal_or_complementary (r.gal τ.toRingEquiv)).resolve_left (by
    rintro ⟨hv,hw⟩
    apply move
    change τ.toRingEquiv (r.mass:ℂ)=(r.mass:ℂ)
    rw [←r.gal_mass τ.toRingEquiv]
    simp only [RealRow.mass,hv,hw])
  refine ⟨τ.symm,τ.injective ?_,τ.injective ?_⟩
  · rw [τ.apply_symm_apply,h.1,←hv]; exact r.gal_v τ.toRingEquiv
  · rw [τ.apply_symm_apply,h.2,←hw]; exact r.gal_w τ.toRingEquiv

end CatLib.RankFour.DualPairCover
