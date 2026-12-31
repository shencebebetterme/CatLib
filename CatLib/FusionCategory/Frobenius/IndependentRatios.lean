/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:03:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RootRatios
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Rational coordinates and their tame roots -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

open IntermediateField
open scoped algebraAdjoinAdjoin

variable {E k K : Type} [Field k] [Field K] [Algebra k K]
    {a y : E → Kˣ} {i : Choice E} {m n : ℕ}

namespace Flag

variable (f : Flag k (values a) i n) (one : ∃ d, a d = 1)

include one in
theorem recover (L : IntermediateField k K) (h : ∀ j, (f.coord a j).val ∈ L)
    (b : E) : (a b).val ∈ L := by
  obtain ⟨d,hd⟩ := one
  have z (c : E) : (a c / a (f.pivot (Fin.last n))).val ∈ L :=
    f.scaled (residue_compatible k a) (S := L.toSubring) L.algebraMap_mem h c (Fin.le_last _)
  have u := L.mul_mem (z b) (L.inv_mem (z d))
  rwa [hd,one_div,Units.val_inv_eq_inv_val,inv_inv,← Units.val_mul,div_mul_cancel] at u

theorem rational : adjoin k (range (values (f.coord a))) ≤ adjoin k (range (values a)) := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨j,rfl⟩
  rw [values,coord,Units.val_div_eq_div_val]
  exact (adjoin k (range (values a))).div_mem (subset_adjoin _ _ (mem_range_self _))
    (subset_adjoin _ _ (mem_range_self _))

include one

theorem field (root : ∀ d, y d ^ m = a d) :
    adjoin k (range (values a)) ≤ adjoin k (range (values (f.coord y))) := by
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨b,rfl⟩
  apply f.recover one _ _ b
  intro j
  rw [coord,← ratio_power root]
  exact pow_mem (show values (f.coord y) j ∈ adjoin k (range (values (f.coord y))) from
    subset_adjoin _ _ (mem_range_self j)) m

theorem exact_field :
    adjoin k (range (values (f.coord a))) = adjoin k (range (values a)) :=
  le_antisymm f.rational (f.field one (m := 1) (fun _ => pow_one _))

theorem algebraic [Algebra.IsAlgebraic (adjoin k (range (values a))) K]
    (root : ∀ d, y d ^ m = a d) :
    Algebra.IsAlgebraic (adjoin k (range (values (f.coord y)))) K := by
  let _ := (IntermediateField.inclusion (f.field one root)).toRingHom.toAlgebra
  have : IsScalarTower (adjoin k (range (values a))) (adjoin k (range (values (f.coord y)))) K :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := adjoin k (range (values a))) _

theorem independent [Algebra.IsAlgebraic (adjoin k (range (values a))) K]
    (root : ∀ d, y d ^ m = a d) {v : Fin n → K} (ind : AlgebraicIndependent k v) :
    AlgebraicIndependent k (values (f.coord y)) := by
  have := f.algebraic one root
  have := Algebra.IsAlgebraic.trans (Algebra.adjoin k (range (values (f.coord y))))
    (adjoin k (range (values (f.coord y)))) K
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite _ _
    ind.cardinalMk_le_trdeg).1

end Flag

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
