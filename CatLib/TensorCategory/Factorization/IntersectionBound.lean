/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:50:35 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OrbitProjective
public import CatLib.TensorCategory.Factorization.IntersectionQuotient

/-! # The dimension criterion for arbitrary intersections -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    [i.Full] [j.Full]

/-- Basak–Gelaki Proposition 3.7 without the fusion hypothesis on the
intersection, together with the bound for arbitrary two-sided actions. -/
theorem intersection_orbit [Fintype (SimpleClass B)] :
    globalFPDim k A * globalFPDim k C ≤ orbitDim (k := k) i j * commonDim k i j ∧
    (TwoSidedExact (k := k) i j →
      globalFPDim k A * globalFPDim k C = orbitDim (k := k) i j * commonDim k i j) := by
  let := FiniteAbelianCategory.finite_simples (C := A) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass A)
  let := Fintype.ofFinite (SimpleClass C)
  rw [← unit_weight]
  exact ⟨orbit_bound.1,fun h => h.dimension_weight⟩

private theorem exact_of_orbit_eq [Fintype (SimpleClass B)]
    (eq : globalFPDim k A * globalFPDim k C = orbitDim (k := k) i j * commonDim k i j)
    (gen : ∀ s : SimpleClass B, Orbit (k := k) i j s.rep) : TwoSidedExact (k := k) i j := by
  let := FiniteAbelianCategory.finite_simples (C := A) (k := k)
  let := FiniteAbelianCategory.finite_simples (C := C) (k := k)
  let := Fintype.ofFinite (SimpleClass A)
  let := Fintype.ofFinite (SimpleClass C)
  rw [← unit_weight] at eq
  intro P p Q q Z
  let L := tensorLeft (i.obj P)
  let R := tensorRight (j.obj Q)
  have base (S : B) [Simple S] : Projective (R.obj (L.obj S)) :=
    Projective.of_iso (R.mapIso (L.mapIso (SimpleClass.repOfIso S)))
      (orbit_projective_of_eq eq (gen _) P Q)
  change Projective (R.obj (L.obj Z))
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) Z
  induction s with
  | zero z => exact (R.map_isZero (L.map_isZero z)).projective
  | snoc S ex simple _ ih =>
    let F := L ⋙ R
    have t : (S.map F).ShortExact := MultiringCategory.exact_right (k := k) _ _
      (MultiringCategory.exact_left (k := k) _ _ ex)
    let : Projective (S.map F).X₁ := ih
    let : Projective (S.map F).X₃ := base _
    exact Projective.of_iso t.splittingOfProjective.isoBinaryBiproduct.symm inferInstance

/-- For any two tensor subcategories the product of their global FP
dimensions is at most the ambient dimension times the dimension of
their intersection. Equality forces both exactness and generation. -/
theorem intersection_criterion :
    globalFPDim k A * globalFPDim k C ≤ globalFPDim k B * commonDim k i j ∧
    (globalFPDim k A * globalFPDim k C = globalFPDim k B * commonDim k i j ↔
      TwoSidedExact (k := k) i j ∧ ∀ s : SimpleClass B, Orbit (k := k) i j s.rep) := by
  let := FiniteAbelianCategory.finite_simples (C := B) (k := k)
  let := Fintype.ofFinite (SimpleClass B)
  have pos : 0 < commonDim k i j := by
    let := ((TensorFunctor.image_subcategory k j).pullback i).finiteTensorCategory k
    unfold commonDim
    exact QuasiTensorStructure.global_dimension_pos k
  let S := Finset.univ.filter fun s : SimpleClass B => Orbit (k := k) i j s.rep
  let v (s : SimpleClass B) := fpDim k s.rep * fpDim k ((SimpleProjectiveCovers.choose k B).obj s)
  have vp (s : SimpleClass B) : 0 < v s := mul_pos (fpDim_of_nonzero k (Simple.not_isZero _))
    (fpDim_of_nonzero k (((SimpleProjectiveCovers.choose k B).isCover s).indecomposable k).1)
  have mem (s : SimpleClass B) : s ∈ S ↔ Orbit (k := k) i j s.rep := by simp [S]
  have upper : orbitDim (k := k) i j ≤ globalFPDim k B := by
    rw [globalFPDim_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun s _ _ => (vp s).le)
  have low := (intersection_orbit (k:=k) (i:=i) (j:=j)).1
  refine ⟨low.trans (mul_le_mul_of_nonneg_right upper pos.le),fun eq => ?_,?_⟩
  · have same := le_antisymm upper (le_of_mul_le_mul_right (eq.ge.trans low) pos)
    have gen (s : SimpleClass B) : Orbit (k := k) i j s.rep := by
      apply (mem s).mp
      by_contra n
      rw [globalFPDim_eq_sum] at same
      exact (Finset.sum_lt_sum_of_subset (f := v) (Finset.subset_univ S) (Finset.mem_univ s)
        n (vp s) (fun t _ _ => (vp t).le)).ne same
    exact ⟨exact_of_orbit_eq (by rw [same,eq]) gen,gen⟩
  rintro ⟨h,g⟩
  have same : S = Finset.univ := Finset.eq_univ_of_forall fun s => (mem s).mpr (g s)
  rw [intersection_orbit.2 h,globalFPDim_eq_sum (C := B) (k:=k)]
  change (∑ s ∈ S, v s) * _ = _
  rw [same]

end CatLib.FiniteFactorization
