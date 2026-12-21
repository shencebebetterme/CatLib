/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:33:25 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiSplitting
public import CatLib.FusionCategory.Grading.DimensionFourIsing
public import CatLib.FusionCategory.Grading.PrimeSquareTransfer
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.CategoryTheory.Abelian.DeligneSimple

/-! # Modular generalized Tambara–Yamagami categories

Natale, arXiv:1110.1686, Theorem 5.5. The Ising factor is characterized
by dimension four and nonpointedness. Its tensor equivalence with a
Tambara–Yamagami category on the group of order two is supplied by
`FusionGrading.isingEquivalence_of_four_nonpointed`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
open DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
  fusionProductCategory productBraiding
set_option backward.isDefEq.respectTransparency false

section Dimension
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- For a simple object, being invertible is equivalent to `FPdim(X)² = 1`. -/
theorem simple_invertible_iff_fpDim_sq_one (X : C) [Simple X] :
    IsTensorInvertible X ↔ fusionFPDim k X ^ 2 = 1 := by
  rw [← fusionFPDim_iso k (SimpleClass.repOfIso X)]
  constructor
  · intro inv
    rw [fusionFPDim_rep_of_invertible k (SimpleClass.of X)
      (inv.of_iso (SimpleClass.repOfIso X).symm), one_pow]
  · exact fun e => (tensorInvertible_of_fusionFPDim_sq k _ e).of_iso (SimpleClass.repOfIso X)

include k in
/-- If every noninvertible simple has squared dimension two, the
product of any two such simples has only invertible constituents. -/
theorem generalizedTambaraYamagami_of_fpDim_sq_two
    (np : ¬ IsPointedTensorCategory (C := C))
    (sq : ∀ X : C, Simple X → ¬ IsTensorInvertible X → fusionFPDim k X ^ 2 = 2) :
    HasGeneralizedTambaraYamagamiRules C := by
  let := SimpleClass.fintype k C
  refine ⟨np, ?_⟩
  intro X Y sx sy nx ny
  have pos (Z : C) [Simple Z] : 1 ≤ fusionFPDim k Z :=
    one_le_fusionFPDim_of_nonzero k Z (fun z => id_nonzero Z (z.eq_of_src _ _))
  have two : fusionFPDim k (X ⊗ Y) = 2 := by
    rw [fusionFPDim_tensor]
    have ex := sq X sx nx
    have ey := sq Y sy ny
    have eq : fusionFPDim k X = fusionFPDim k Y := by nlinarith [pos X, pos Y]
    rw [eq, ← pow_two, ey]
  rw [← ClosedSimpleClasses.invertibles_property k C]
  rintro i ⟨f, hf⟩
  change IsTensorInvertible i.rep
  by_contra ni
  have ei := sq i.rep inferInstance ni
  let := mono_of_nonzero_from_simple hf
  by_cases iso : IsIso f
  · rw [fusionFPDim_iso k (asIso f), two] at ei
    norm_num at ei
  · have gap := fusionFPDim_gap_of_mono k f iso
    nlinarith [pos i.rep]

end Dimension

namespace HasGeneralizedTambaraYamagamiRules
section
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C A D : Type 1} [Category.{0} C] [Category.{0} A] [Category.{0} D]
    [BraidedFusionCategory k C] [BraidedFusionCategory k A] [BraidedFusionCategory k D]

/-- Any braided presentation as a pointed factor times a nonpointed
dimension-four factor has generalized Tambara–Yamagami fusion rules. -/
theorem of_product_over (pt : IsPointedTensorCategory (C := A))
    (dim : fusionGlobalFPDim (C := D) k = 4) (np : ¬ IsPointedTensorCategory (C := D))
    (E : LinearBraidedEquivalence k (FusionProduct k A D) C) :
    HasGeneralizedTambaraYamagamiRules C := by
  let := SimpleClass.fintype k D
  let F := E.equiv.functor
  let T := ofFusion k A D
  have mass (X : A) (Y : D) [Simple X] :
      fusionFPDim k (F.obj (T.tensor.obj.obj (X,Y))) ^ 2 = fusionFPDim k Y ^ 2 := by
    rw [fusionFPDim_map k F (fun U V => (Functor.Monoidal.μIso F U V).symm)
      (Functor.Monoidal.εIso F).symm, fusionProduct_objFPDim, mul_pow,
      (simple_invertible_iff_fpDim_sq_one k X).mp (pt X inferInstance), one_mul]
  apply generalizedTambaraYamagami_of_fpDim_sq_two k
  · intro all
    apply np
    intro Y sy
    let : Simple (𝟙_ A) := FusionCategory.simpleUnit k
    let := T.simple_pair (split_of_isAlgClosed A k) (𝟙_ A) Y
    apply (simple_invertible_iff_fpDim_sq_one k Y).mpr
    rw [← mass (𝟙_ A) Y]
    have sm := simple_obj F (T.tensor.obj.obj (𝟙_ A,Y))
    exact (simple_invertible_iff_fpDim_sq_one k _).mp (all _ sm)
  · intro Z sz nz
    let := simple_obj E.equiv.inverse Z
    obtain ⟨X, Y, sx, sy, ⟨e⟩⟩ := T.exists_iso_simple_pair (split_of_isAlgClosed A k)
      (E.equiv.inverse.obj Z)
    have eq : fusionFPDim k Z ^ 2 = fusionFPDim k (SimpleClass.of Y).rep ^ 2 := by
      let u : F.obj (T.tensor.obj.obj (X,Y)) ≅ Z := F.mapIso e ≪≫ E.equiv.counitIso.app Z
      rw [← fusionFPDim_iso k u, mass,
        fusionFPDim_iso k (SimpleClass.repOfIso Y)]
    have alt := FusionGrading.simple_sq_of_prime_square_of_charZero k Nat.prime_two
      (C := D) (by norm_num; exact dim) (SimpleClass.of Y)
    rw [← eq] at alt
    exact_mod_cast alt.resolve_left (mt (simple_invertible_iff_fpDim_sq_one k Z).mpr nz)

/-- Natale 5.5. For a nondegenerate braided fusion category, the fusion
rule condition is equivalent to the existence of a pointed modular factor
with a nonpointed dimension-four modular centralizer. The equivalence is
given by multiplication on the actual Deligne product. -/
theorem iff_pointed_ising_over [Fintype (SimpleClass C)] (nd : IsMugerNondegenerate C) :
    HasGeneralizedTambaraYamagamiRules C ↔
      ∃ S : ClosedSimpleClasses k C, IsPointedTensorCategory (C := S.Category) ∧
        IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
        S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
        Nonempty (LinearBraidedEquivalence k
          (FusionProduct k S.Category S.centralizer.Category) C) := by
  constructor
  · intro h
    obtain ⟨S, pt, ns, nc, dim, np⟩ := h.exists_pointed_factor_over k nd
    exact ⟨S, pt, ns, nc, dim, np, ⟨S.mugerBraidedEquivalence ns⟩⟩
  · rintro ⟨S, pt, _, _, dim, np, ⟨e⟩⟩
    let := BraidedFusionCategory.ofExisting k S.Category
    let := BraidedFusionCategory.ofExisting k S.centralizer.Category
    exact of_product_over k (A := S.Category) (D := S.centralizer.Category) pt dim np e

end

variable {C A D : Type 1} [Category.{0} C] [Category.{0} A] [Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ A] [BraidedFusionCategory ℂ D]

/-- Any braided presentation as a pointed factor times a nonpointed
dimension-four factor has generalized Tambara–Yamagami fusion rules. -/
theorem of_product (pt : IsPointedTensorCategory (C := A))
    (dim : fusionGlobalFPDim (C := D) ℂ = 4) (np : ¬ IsPointedTensorCategory (C := D))
    (E : LinearBraidedEquivalence ℂ (FusionProduct ℂ A D) C) :
    HasGeneralizedTambaraYamagamiRules C := by
  exact of_product_over ℂ pt dim np E

/-- Natale 5.5. For a nondegenerate braided fusion category, the fusion
rule condition is equivalent to the existence of a pointed modular factor
with a nonpointed dimension-four modular centralizer. The equivalence is
given by multiplication on the actual Deligne product. -/
theorem iff_pointed_ising [Fintype (SimpleClass C)] (nd : IsMugerNondegenerate C) :
    HasGeneralizedTambaraYamagamiRules C ↔
      ∃ S : ClosedSimpleClasses ℂ C, IsPointedTensorCategory (C := S.Category) ∧
        IsMugerNondegenerate S.Category ∧ IsMugerNondegenerate S.centralizer.Category ∧
        S.centralizer.fpDim = 4 ∧ ¬ IsPointedTensorCategory (C := S.centralizer.Category) ∧
        Nonempty (LinearBraidedEquivalence ℂ
          (FusionProduct ℂ S.Category S.centralizer.Category) C) := by
  exact iff_pointed_ising_over ℂ nd

end HasGeneralizedTambaraYamagamiRules

open TambaraYamagami

/-- A braided Ising category admits a braided presentation on one of the
two Tambara–Yamagami models of the cyclic group of order two. -/
theorem FusionGrading.braidedIsing_of_four_nonpointed {C : Type*} [CategoryTheory.Category.{0} C]
    [BraidedFusionCategory ℂ C] (dim : fusionGlobalFPDim (C := C) ℂ = 4)
    (np : ¬ IsPointedTensorCategory (C := C)) :
    ∃ (ε : ℤˣ) (_b : BraidedCategory (TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε))),
      Nonempty (LinearBraidedEquivalence ℂ
        (TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε)) C) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨ε, E, ⟨m⟩, lin⟩ := FusionGrading.isingEquivalence_of_four_nonpointed dim np
  let := E.inverseMonoidal
  let b := BraidedCategory.ofFullyFaithful E.inverse
  let : E.inverse.Braided := { E.inverseMonoidal with
    braided := by
      intro X Y
      simp +instances [b, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨ε, b, ⟨{ equiv := E.symm
                  braided := inferInstanceAs E.inverse.Braided
                  additive := inferInstanceAs E.inverse.Additive
                  linear := inferInstanceAs (E.inverse.Linear ℂ) }⟩⟩

/-- A braided Ising presentation in characteristic zero, using a primitive
eighth root in the ground field to specify the parameter. -/
theorem FusionGrading.braidedIsing_of_four_nonpointed_over (k : Type)
    [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [CategoryTheory.Category.{0} C]
    [BraidedFusionCategory k C] (dim : fusionGlobalFPDim (C := C) k = 4)
    (np : ¬ IsPointedTensorCategory (C := C)) :
    ∃ (q : k) (hq : IsPrimitiveRoot q 8)
      (_b : BraidedCategory (TambaraYamagami.Category (isingPairing k) (isingTau q hq))),
      Nonempty (LinearBraidedEquivalence k
        (TambaraYamagami.Category (isingPairing k) (isingTau q hq)) C) := by
  obtain ⟨_,q,hq,E,⟨m⟩,lin⟩ :=
    (FusionGrading.prime_square_classification_of_charZero k Nat.prime_two (C := C)
      (by norm_num; exact dim)).resolve_left np
  let := E.inverseMonoidal
  let b := BraidedCategory.ofFullyFaithful E.inverse
  let : E.inverse.Braided := { E.inverseMonoidal with
    braided := by
      intro X Y
      simp +instances [b, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨q, hq, b, ⟨{
    equiv := E.symm
    braided := inferInstanceAs E.inverse.Braided
    additive := inferInstanceAs E.inverse.Additive
    linear := inferInstanceAs (E.inverse.Linear k) }⟩⟩

end CatLib
