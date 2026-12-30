/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:02:46 +08:00
-/
import results.CondensationChains

/-! # Applications of the condensation chain reader

The examples use only the subject import. The last two combine the general
lifting theorem with restriction of equivariance.
-/

open CategoryTheory CatLib CatLib.CondensableAlgebraClass
open scoped CategoryTheory.Obj
noncomputable section

universe u v
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type*} [Category.{v} C]
    [FusionCategory k C] [BraidedCategory C]

section Dominant
variable [CharZero k] {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    {F : C ⥤ D} [F.Braided] [F.Linear k]
    {R : D ⥤ C} [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal]
    (dom : IsDominant F)

include dom a

-- Test maximality of the induced algebra entirely on carriers in the source.
example : IsMax (of (TensorFunctor.induced_condensable (k := k) a)) ↔
    ∀ (A : C) [MonObj A], IsConnectedEtaleAlgebraObject k A → tensorKernel F A := by
  let := (adjunction_additive a).1
  exact (dom.isMax_induced_iff a).trans dom.completelyAnisotropic_iff

end Dominant

section Comparisons
universe s d
variable [CharZero k] (P Q T : BraidedQuotient.{s,d} k C)

-- Counting extensions along a quotient map recovers the step index
-- of the induced connected étale algebras.
example (h : Maximal Transparent (of (TensorFunctor.induced_condensable (k := k) T.adj)))
    (f : P ⟶ Q) (g : P ⟶ T) :
    (Nat.card {u : Q ⟶ T // f ≫ u = g} : ℝ) =
      fpIndex (of (TensorFunctor.induced_condensable (k := k) P.adj))
        (of (TensorFunctor.induced_condensable (k := k) Q.adj)) := by
  have w := (T.dominant.weaklyTerminal_iff_maximal_induced T.adj).mpr h
  have pos := lt_of_lt_of_le zero_lt_one (one_le_fusionGlobalFPDim k C)
  rw [BraidedQuotient.card_fiber w f g, fpIndex, fpDim_of, fpDim_of]
  change _ = fusionFPDim k Q.algebra.X / fusionFPDim k P.algebra.X
  rw [P.fpDim_algebra, Q.fpDim_algebra, div_div_div_cancel_left' _ _ pos.ne']

end Comparisons

section Equivariance
open CategoricalGroupAction CatLib.EquivariantObject
open scoped CatLib.EquivariantObject.SubgroupAction CatLib.FiniteGroupRepresentations Classical
variable {G : Type u} [Group G] [Fintype G] [NeZero (Fintype.card G : k)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C] [IsBraidedGroupAction G C]
    (H : Subgroup G)

-- Arbitrary subgroup, no anisotropy required. The entire ordered sequence
-- can be realized above Fun(G/H) iff it can start at the unit in C^H.
example (indices : List ℝ) :
    Nonempty (terminalSeries (cosetClass k H C) indices) ↔
      Nonempty (terminalSeries (⊥ : CondensableAlgebraClass k (EquivariantObject H C)) indices) := by
  let a := cosetAlgebra_etale k H C
  let := LocalModules.braidedFusion k (cosetAlgebra k H C).X a
  let := (LocalModules.braidedFusion k (cosetAlgebra k H C).X a).rigid
  refine (LocalModules.terminalSeries_iff k _ a indices).trans ?_
  simpa only [map_bot] using
    ((cosetCondensation k H C).terminalSeriesEquiv ⊥ indices).nonempty_congr

-- If C is completely anisotropic, the regular algebra is greatest.
-- Any chain from Fun(G/H) to a maximal algebra then has total index |H|.
example (anis : IsCompletelyAnisotropic k C) (indices : List ℝ)
    (q : terminalSeries (cosetClass k H C) indices) :
    indices.prod = (Nat.card H : ℝ) := by
  obtain ⟨p, head, last, rfl⟩ := q
  have end_eq : p.last = cosetClass k (⊥ : Subgroup G) C :=
    last.eq_of_le ((regular_isTop_iff k G C).mpr anis p.last)
  have dim (K : Subgroup G) : fpDim (cosetClass k K C) = K.index :=
    fpDim_cosetAlgebra k K C
  have hn : (H.index : ℝ) ≠ 0 := by exact_mod_cast H.index_ne_zero_of_finite
  rw [prod_fpIndices, head, end_eq, fpIndex, dim, dim, Subgroup.index_bot,
    div_eq_iff hn, ← Nat.cast_mul, H.card_mul_index]

end Equivariance
