/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.SphericalCover.SignedField
public import CatLib.Classification.RankThree.Cubic.CyclotomicComplex
public import CatLib.FusionCategory.Dimension.GaloisDimension
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Total reality and trace identities for the signed cubic field -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree

open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open SelfDualSphericalization CatLib.RankTwo IntermediateField Matrix
open scoped Matrix ComplexConjugate
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
open scoped CatLib.SelfDualSphericalization.Cover

/-- The signed dimensions are regarded as elements of their generated field. -/
def liftDimensionInField (i : Fin 3) : adjoin ℚ (Set.range (liftDimension sd e)) :=
  ⟨liftDimension sd e i, subset_adjoin _ _ ⟨i,rfl⟩⟩

include hu in
/-- The trace of each signed coordinate divided by its codegree is its
coefficient at the unit. This gives all three identities in (2.10). -/
theorem liftDimension_trace (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) (i : Fin 3) :
    let L := adjoin ℚ (Set.range (liftDimension sd e))
    let v := liftDimensionInField sd e
    Algebra.trace ℚ L (v i / (v ⬝ᵥ v)) = if i = 0 then 1 else 0 := by
  classical
  let a := liftDimension sd e
  let L := adjoin ℚ (Set.range a)
  let v := liftDimensionInField sd e
  let : FiniteDimensional ℚ L := (liftDimensionField_finite sd e hu).1
  obtain ⟨σ, τ, liftEq, _⟩ := three_complex_lifts L (liftDimensionField_eq_fp sd e hu P hc ht).2
  have cols := (canonicalSignedCharacter sd e hu).cubic_columns (liftDimension_dot_ne_zero sd e) L rfl σ τ liftEq i
  let q : L := v i / (v ⬝ᵥ v)
  have coeD : L.val (v ⬝ᵥ v) = a ⬝ᵥ a := by
    rw [dotProduct,map_sum,dotProduct]
    exact Finset.sum_congr rfl fun j _ => map_mul L.val _ _
  have coe : (q : ℂ) = a i / (a ⬝ᵥ a) := by
    change L.val (v i / (v ⬝ᵥ v)) = _
    rw [map_div₀,coeD]
    rfl
  apply (algebraMap ℚ ℂ).injective
  calc
    algebraMap ℚ ℂ (Algebra.trace ℚ L q) = ∑ f : L →ₐ[ℚ] ℂ, f q := trace_eq_sum_embeddings ℂ
    _ = ∑ j, σ j q := (σ.sum_comp (fun f => f q)).symm
    _ = ∑ j, τ j (q : ℂ) := Finset.sum_congr rfl fun j _ => (liftEq j q).symm
    _ = if i = 0 then 1 else 0 := by rw [coe]; exact cols
    _ = algebraMap ℚ ℂ (if i = 0 then 1 else 0) := by split <;> simp


include hu in
/-- Every embedding of the cubic dimension field has real image. -/
theorem liftDimensionField_totallyReal (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    NumberField.IsTotallyReal (adjoin ℚ (Set.range (liftDimension sd e))) := by
  let L := adjoin ℚ (Set.range (liftDimension sd e))
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  obtain ⟨σ, τ, liftEq, _⟩ := three_complex_lifts L (liftDimensionField_eq_fp sd e hu P hc ht).2
  have fixed (i : Fin 3) {x : ℂ} (hx : x ∈ L) : conj (τ i x) = τ i x := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      rw [show liftDimension sd e j = _ from (coverPivotal_dimension sd (positive sd (e j))).symm]
      exact sphericalDimension_galois_real (coverPivotal sd) (coverPivotal_spherical sd) (τ i) (positive sd (e j))
    | algebraMap q => simp
    | add _ _ _ _ hx hy => simp [hx,hy]
    | inv _ _ hx => simp [hx]
    | mul _ _ _ _ hx hy => simp [hx,hy]
  refine ⟨fun w => NumberField.InfinitePlace.isReal_iff.mpr <| NumberField.ComplexEmbedding.isReal_iff.mpr ?_⟩
  let f := w.embedding
  obtain ⟨i, hi⟩ := σ.surjective f.toRatAlgHom
  apply RingHom.ext
  intro z
  change conj (f z) = f z
  have eq : τ i (z : ℂ) = f z := (liftEq i z).trans (DFunLike.congr_fun hi z)
  exact eq ▸ fixed i z.property

end CatLib.RankThree
