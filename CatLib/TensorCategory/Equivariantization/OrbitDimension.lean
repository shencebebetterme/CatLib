/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:55:15 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Orbit
public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
public import CatLib.TensorCategory.Equivariantization.FPDim
public import CatLib.CategoryTheory.Semisimple.Multiplicity

/-!
# Dimensions of simple equivariant objects (EGNO 4.15.9)

For a simple equivariant object `Y`, the underlying object is semisimple
and all its simple summands lie in one orbit. Count the copies of each
class by the dimension of its Hom space divided by the dimension of its
endomorphism algebra. This proves (4.23) over an algebraically closed
field and keeps the endomorphism factor for arbitrary fields.

The acting group is finite. Its order need not be invertible in the field.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject

open CategoryTheory Limits CategoricalGroupAction GrothendieckRing
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {G C : Type*} [Group G] [Finite G] [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C]

section Multiplicities
variable [LocallyFinite k C] {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]
    {f : X ⟶ Y.obj} {n : ℕ} (v : Fin n → SimpleClass C) (e : Y.obj ≅ ⨁ fun j => (v j).rep)

include k e in
/-- Every constituent in any decomposition of the carrier has class in the orbit of `X`. -/
theorem mem_simpleOrbit_of_decomposition (hf : f ≠ 0) (j : Fin n) :
    v j ∈ simpleOrbit G X := by
  rw [mem_simpleOrbit_iff, ← exists_nonzero_iff_orbit k (Y := Y) hf]
  let a := biproduct.ι (fun j => (v j).rep) j
  exact ⟨a ≫ e.inv, fun h => Simple.not_isZero (v j).rep (IsZero.of_mono_eq_zero _ h)⟩

variable [∀ g : G, (act C g).Linear k]

omit [Finite G] [Simple Y] in
include e in
/-- On every orbit class, the number of copies times the dimension of the
simple endomorphism algebra equals the dimension of the multiplicity space. -/
theorem card_fiber_mul_finrank_end (i : SimpleClass C) (hi : i ∈ simpleOrbit G X) :
    Fintype.card {j // v j = i} * Module.finrank k (X ⟶ X) =
      Module.finrank k (X ⟶ Y.obj) := by
  obtain ⟨g, ⟨u⟩⟩ := (mem_simpleOrbit_iff G X i).mp hi
  let a := LinearEquiv.ofBijective ((act C g).mapLinearMap k (X := X) (Y := X))
    ⟨(act C g).map_injective, (act C g).map_surjective⟩
  have endRank : Module.finrank k (X ⟶ X) = Module.finrank k (i.rep ⟶ i.rep) :=
    a.finrank_eq.trans (Linear.homCongr k u u).finrank_eq.symm
  rw [endRank, ← i.finrank_hom_of_decomposition k v e]
  exact (Linear.homCongr k u (Iso.refl Y.obj)).finrank_eq.trans (finrank_hom_act_obj k X Y g)

include e in
/-- Counting all summands one orbit class at a time, without assuming
that the ambient category has only finitely many simple classes. -/
theorem card_decomposition_mul_finrank_end (hf : f ≠ 0) :
    n * Module.finrank k (X ⟶ X) =
      Module.finrank k (X ⟶ Y.obj) * (simpleStabilizer G X).index := by
  have fin : (simpleOrbit G X).Finite := by
    let := simpleAction G C
    exact Set.finite_range fun g : G => g • SimpleClass.of X
  let S := fin.toFinset
  have cover : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).MapsTo v S :=
    fun j _ => fin.mem_toFinset.mpr (mem_simpleOrbit_of_decomposition k v e hf j)
  have count := Finset.card_eq_sum_card_fiberwise cover
  rw [Finset.card_univ, Fintype.card_fin] at count
  have fiber (i : SimpleClass C) (hi : i ∈ S) :
      (Finset.univ.filter fun j => v j = i).card * Module.finrank k (X ⟶ X) =
        Module.finrank k (X ⟶ Y.obj) := by
    rw [← Fintype.card_subtype]
    exact card_fiber_mul_finrank_end k v e i (fin.mem_toFinset.mp hi)
  conv_lhs => rw [count, Finset.sum_mul, Finset.sum_congr rfl fiber, Finset.sum_const]
  rw [smul_eq_mul, mul_comm, ← simpleOrbit_ncard, Set.ncard_eq_toFinset_card _ fin]

end Multiplicities

section Dimension

attribute [local instance] isTensorCategory

variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsTensorCategory k C] [TensorGroupAction k G C] [Fintype (SimpleClass C)]
    {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y] {f : X ⟶ Y.obj}

/-- All summands have the same FP dimension. Their number is the length
of the semisimple carrier, including every copy of each simple. -/
theorem compositionFPDim_obj_of_decomposition (hf : f ≠ 0) {n : ℕ}
    (v : Fin n → SimpleClass C) (e : Y.obj ≅ ⨁ fun j => (v j).rep) :
    (compositionPositiveBasis k).fpDim (of Y.obj) =
      n * (compositionPositiveBasis k).fpDim (of X) := by
  have dim (j : Fin n) : (compositionPositiveBasis k).fpDim (of (v j).rep) =
      (compositionPositiveBasis k).fpDim (of X) := by
    have h := mem_simpleOrbit_of_decomposition k v e hf j
    obtain ⟨g, ⟨a⟩⟩ := (mem_simpleOrbit_iff G X _).mp h
    rw [of_iso a, compositionFPDim_act]
  rw [of_iso e, of_biproduct, map_sum]
  simp only [dim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The orbit formula over any field. The extra factor is needed when
the endomorphism division algebra of a simple need not be the ground field. -/
theorem compositionFPDim_simple_mul_finrank_end (hf : f ≠ 0) :
    letI := finiteSimpleClasses k G C
    letI := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
    (compositionPositiveBasis k).fpDim (of Y) * Module.finrank k (X ⟶ X) =
      (Module.finrank k (X ⟶ Y.obj) : ℝ) * (simpleStabilizer G X).index *
        (compositionPositiveBasis k).fpDim (of X) := by
  let := finiteSimpleClasses k G C
  let := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
  obtain ⟨n, v, ⟨e⟩⟩ := (semisimple_obj_of_simple k Y).exists_rep_decomposition
  have count := card_decomposition_mul_finrank_end k v e hf
  rw [← compositionFPDim_forget, compositionFPDim_obj_of_decomposition k hf v e,
    mul_right_comm, ← Nat.cast_mul, count, Nat.cast_mul]

/-- EGNO 4.15.9, equation (4.23). For a simple equivariant `Y` containing
`X` after forgetting, the multiplicity space `V` of Remark 4.15.8 is
`Hom(X, Y.obj)`. The group may act in modular characteristic. -/
theorem compositionFPDim_simple [IsAlgClosed k] (hf : f ≠ 0) :
    letI := finiteSimpleClasses k G C
    letI := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
    (compositionPositiveBasis k).fpDim (of Y) =
      (Module.finrank k (X ⟶ Y.obj) : ℝ) * (simpleStabilizer G X).index *
        (compositionPositiveBasis k).fpDim (of X) := by
  simpa only [finrank_endomorphism_simple_eq_one k X, Nat.cast_one, mul_one] using
    compositionFPDim_simple_mul_finrank_end k (Y := Y) hf

end Dimension
end CatLib.EquivariantObject
