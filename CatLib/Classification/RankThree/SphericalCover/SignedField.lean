module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.SphericalCover.SignedCharacter
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Degree of the field of signed dimensions -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.RankTwo SelfDualSphericalization IntermediateField Matrix
open scoped Matrix IntermediateField
set_option backward.isDefEq.respectTransparency false

/-- A finite list containing one whose pairwise products belong to its rational
span generates a field of degree at most the length of the list. -/
theorem adjoin_finite_of_products {Ω ι : Type*} [Field Ω] [CharZero Ω] [Fintype ι]
    (a : ι → Ω) (unit : 1 ∈ Set.range a)
    (mul : ∀ i j, a i * a j ∈ Submodule.span ℚ (Set.range a)) :
    FiniteDimensional ℚ (adjoin ℚ (Set.range a)) ∧ Module.finrank ℚ (adjoin ℚ (Set.range a)) ≤ Fintype.card ι := by
  classical
  let V := Submodule.span ℚ (Set.range a)
  have one : (1 : Ω) ∈ V := Submodule.subset_span unit
  have closed {x y : Ω} (hx : x ∈ V) (hy : y ∈ V) : x*y ∈ V := by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem _ _ hi hj => obtain ⟨i,rfl⟩ := hi; obtain ⟨j,rfl⟩ := hj; exact mul i j
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ hx hy => simpa only [add_mul] using V.add_mem hx hy
    | add_right _ _ _ _ _ _ hx hy => simpa only [mul_add] using V.add_mem hx hy
    | smul_left r _ _ _ _ h => simpa only [smul_mul_assoc] using V.smul_mem r h
    | smul_right r _ _ _ _ h => simpa only [mul_smul_comm] using V.smul_mem r h
  let A : Subalgebra ℚ Ω := {
    carrier := V
    add_mem' := V.add_mem
    zero_mem' := V.zero_mem
    one_mem' := one
    mul_mem' := closed
    algebraMap_mem' := fun r => by simpa [Algebra.smul_def] using V.smul_mem r one }
  let : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range a)
  let : FiniteDimensional ℚ A := inferInstanceAs (FiniteDimensional ℚ V)
  let K := Algebra.IsAlgebraic.toIntermediateField A
  let : FiniteDimensional ℚ K := inferInstanceAs (FiniteDimensional ℚ A)
  have le : adjoin ℚ (Set.range a) ≤ K := adjoin_le_iff.mpr (fun _ hx => Submodule.subset_span hx)
  let : FiniteDimensional ℚ (adjoin ℚ (Set.range a)) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  exact ⟨inferInstance, (IntermediateField.finrank_le_of_le_right le).trans (finrank_range_le_card a)⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)

open scoped CatLib.SelfDualSphericalization.Cover

include hu in
/-- The dimension field of the actual sphericalization has degree at most three. -/
theorem liftDimensionField_finite :
    FiniteDimensional ℚ (adjoin ℚ (Set.range (liftDimension sd e))) ∧
      Module.finrank ℚ (adjoin ℚ (Set.range (liftDimension sd e))) ≤ 3 := by
  let a := liftDimension sd e
  let V := Submodule.span ℚ (Set.range a)
  apply adjoin_finite_of_products a ⟨0,liftDimension_unit sd e hu⟩
  intro i j
  have eq : a i * a j = ∑ l : SimpleClass C,
      (signedCoefficient sd (e i) (e j) l : ℂ) * quantumDimension ℂ (lift sd l.rep).1.hom := by
    simpa [a,liftDimension,signedCoefficient] using dimension_product sd (e i) (e j)
  rw [eq, ← e.sum_comp]
  apply V.sum_mem
  intro l _
  let z := signedCoefficient sd (e i) (e j) (e l)
  have mem : a l ∈ V := Submodule.subset_span ⟨l,rfl⟩
  simpa [Algebra.smul_def, z, a, liftDimension] using V.smul_mem (z : ℚ) mem

/-- The Frobenius–Perron dimension of a rank-three self-dual category is a
root of the codegree polynomial of its actual based table. -/
theorem fp_codegree_root (P : Parameters) (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    Polynomial.aeval (fusionGlobalFPDim (C := C) ℂ : ℂ) (P.codegreePolynomial.map (Int.castRingHom ℚ)) = 0 := by
  classical
  let b := fun i : Fin 3 => (P.dimension i : ℂ)
  obtain ⟨χ, hχ⟩ := ModularDimension.exists_character e P.dimension (ht ▸ P.dimension_character)
  have pos (i : SimpleClass C) : 0 < χ (GrothendieckRing.of i.rep) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hχ]
    exact P.dimension_character.positive _
  have bu : b 0 = 1 := by
    have t := P.dimension_character.map_mul 0 0
    simp [selfDualTable, Fin.sum_univ_three] at t
    dsimp only [b]
    exact_mod_cast (mul_eq_left₀ (P.dimension_character.positive 0).ne').mp t
  have hb : P.CharacterEquations b := by
    obtain ⟨xx, yy, xy, _⟩ := P.dimension_equations
    exact ⟨bu, by dsimp only [b]; exact_mod_cast xx, by dsimp only [b]; exact_mod_cast yy,
      by dsimp only [b]; exact_mod_cast xy⟩
  have bd : b ⬝ᵥ b = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ pos, ← Equiv.sum_comp e]
    simp [dotProduct, b, ← pow_two, hχ]
  exact bd ▸ hb.codegree_isRoot

include hu in
/-- In the cubic case the three canonical lifted dimensions generate exactly
the field of the unsigned FP codegree, of degree three over the rationals. -/
theorem liftDimensionField_eq_fp (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let L := adjoin ℚ (Set.range (liftDimension sd e))
    L = ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯ ∧ Module.finrank ℚ L = 3 := by
  classical
  let L := adjoin ℚ (Set.range (liftDimension sd e))
  let d := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  have dim := P.codegreeField_finrank hc (fp_codegree_root e P ht)
  have contain : d ∈ L := globalFPDim_mem_liftDimensionField sd L.toSubfield (fun i => by
    obtain ⟨a,rfl⟩ := e.surjective i
    exact subset_adjoin ℚ _ ⟨a,rfl⟩)
  have le : ℚ⟮d⟯ ≤ L := adjoin_simple_le_iff.mpr contain
  obtain ⟨fin, ub⟩ := liftDimensionField_finite sd e hu
  let : FiniteDimensional ℚ L := fin
  have same : ℚ⟮d⟯ = L := IntermediateField.eq_of_le_of_finrank_le le (ub.trans (by exact dim.ge))
  refine ⟨same.symm, ?_⟩
  change Module.finrank ℚ L = 3
  rw [← same]
  exact dim

omit [Fintype (SimpleClass C)] in
/-- The squared length of the signed character is nonzero, as the dimension
of its unit coordinate is one and every signed lift is spherical. -/
theorem liftDimension_dot_ne_zero : liftDimension sd e ⬝ᵥ liftDimension sd e ≠ 0 := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let a := liftDimension sd e
  have real (i : Fin 3) : ((a i).re : ℂ) = a i :=
    Complex.conj_eq_iff_re.mp (by
      rw [show a i = _ from (coverPivotal_dimension sd (positive sd (e i))).symm]
      exact sphericalDimension_real (coverPivotal sd) (coverPivotal_spherical sd) _)
  have nz (i : Fin 3) : a i ≠ 0 := FusionCenter.simple_quantumDimension_ne_zero ℂ (lift sd (e i).rep).1
  have pos : 0 < ∑ i, (a i).re ^ 2 := Finset.sum_pos (fun i _ => sq_pos_of_ne_zero (fun h =>
    nz i ((real i).symm.trans (by simp [h])))) Finset.univ_nonempty
  have eq : ((∑ i, (a i).re^2 : ℝ) : ℂ) = a ⬝ᵥ a := by
    simp [dotProduct, ← pow_two, real]
  exact eq ▸ (show ((∑ i, (a i).re^2 : ℝ) : ℂ) ≠ 0 by exact_mod_cast pos.ne')

end CatLib.RankThree
