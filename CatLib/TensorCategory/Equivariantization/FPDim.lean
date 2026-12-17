/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:53:42 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Finiteness
public import CatLib.TensorCategory.Equivariantization.Rigid
public import CatLib.TensorCategory.DominantEquivalence

/-! # Object dimensions in equivariantization (EGNO 4.15.9)

A simple equivariant object is a quotient of the induction of a simple
subobject of its carrier. Thus finiteness of the set of simple classes
passes to the equivariantization by a finite group, without any projective
covers. Proposition 4.5.7 then applies to the action and forgetful functors
in every characteristic, including those dividing the group order.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory CategoricalGroupAction GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

namespace GrothendieckRing

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]

/-- Zero objects represent zero in the Grothendieck ring. -/
theorem of_isZero {X : C} (h : IsZero X) : of X = 0 := by
  let S := ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) (by simp)
  have e : of X = of X + of X := of_shortExact S (ShortComplex.Splitting.ofIsZero S h h h).shortExact
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

/-- The class of a finite biproduct is the sum of the classes of its terms.
Split off one projection at a time, using its kernel to omit that summand. -/
theorem of_biproduct {J : Type*} [Fintype J] (V : J → C) :
    of (⨁ V) = ∑ j, of (V j) := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    have z : IsZero (⨁ V) :=
      (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j => isEmptyElim j)
    rw [of_isZero z, Fintype.sum_empty]
  | inr h =>
    let i := h.some
    let p := biproduct.π V i
    have ex : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel _ }
    let : Fintype {j : J // j = i} := Subtype.fintype (fun j => j = i)
    have sum := Fintype.sum_subtype_add_sum_subtype (fun j => j = i) (fun j => of (V j))
    rw [Fintype.sum_unique] at sum
    calc
      of (⨁ V) = of (kernel p) + of (V i) := of_shortExact _ ex
      _ = of (V i) + ∑ j : {j // j ≠ i}, of (V j.val) := by
        rw [add_comm, of_iso (kernelBiproductπIso V i), of_biproduct]
        rfl
      _ = ∑ j, of (V j) := sum
termination_by Fintype.card J
decreasing_by exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)

end GrothendieckRing

namespace EquivariantObject

section Finiteness

variable (k G C : Type*) [Field k] [Group G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] [Linear k C] [LocallyFinite k C]

/-- For any group, the faithful exact forgetful functor detects finite length
and embeds each equivariant Hom space into a finite-dimensional space. -/
theorem locallyFiniteOfAction [∀ g : G, (act C g).Linear k] :
    LocallyFinite k (EquivariantObject G C) where
  hom_finite _ _ := FiniteDimensional.of_injective ((forget G C).mapLinearMap k)
    (forget G C).map_injective
  finite_length := HasFiniteLength.of_faithful_exact k (forget G C)

variable [Finite G]

include k in
/-- A simple equivariant object is a quotient of the induction of a simple representative. -/
theorem simple_quotient_induction (Y : EquivariantObject G C) [Simple Y] :
    ∃ (i : SimpleClass C) (f : (induction G C).obj i.rep ⟶ Y), Epi f := by
  have nz : ¬ IsZero Y.obj := fun z => id_nonzero Y (Hom.ext (z.eq_zero_of_src _))
  obtain ⟨X, s, m, hm⟩ := (LocallyFinite.finite_length (k := k) Y.obj).exists_simple_mono nz
  let i := SimpleClass.of X
  let a : i.rep ⟶ Y.obj := (SimpleClass.repOfIso X).hom ≫ m
  refine ⟨i, inductionDesc (Y := Y) a, epi_of_nonzero_to_simple ?_⟩
  intro h
  have z : a = 0 := by rw [← inductionι_desc (Y := Y) a, h, zero_hom, comp_zero]
  exact Simple.not_isZero i.rep (IsZero.of_mono_eq_zero a z)

include k in
/-- A finite group acting on a length category with finitely many simple
classes again yields finitely many simple classes. -/
theorem finiteSimpleClasses [Finite (SimpleClass C)] :
    Finite (SimpleClass (EquivariantObject G C)) := by
  let s (i : SimpleClass C) :=
    (HasFiniteLength.of_faithful_exact k (forget G C) ((induction G C).obj i.rep)).some
  let I := (i : SimpleClass C) × ↥(s i).factors.toFinset
  apply Finite.of_surjective (fun a : I => a.2.val)
  intro j
  obtain ⟨i, f, hf⟩ := simple_quotient_induction k G C j.rep
  have nz : f ≠ 0 := fun z => Simple.not_isZero j.rep (IsZero.of_epi_eq_zero f z)
  exact ⟨⟨i, j, by simpa using (s i).mem_factors_of_nonzero nz⟩, rfl⟩

end Finiteness

section Tensor

variable (k G C : Type*) [Field k] [Group G] [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsTensorCategory k C] [TensorGroupAction k G C]

/-- Equivariantization of a tensor category is a tensor category. The group
need not be finite for this assertion. -/
theorem isTensorCategory : IsTensorCategory k (EquivariantObject G C) := by
  let := locallyFiniteOfAction k G C
  let : IsMultitensorCategory k (EquivariantObject G C) := {}
  exact { (inferInstance : IsMultitensorCategory k (EquivariantObject G C)) with
    unit_scalars := scalarEnd k (𝟙_ (EquivariantObject G C))
      (IsTensorCategory.unit_scalars (k := k) (C := C)) }

variable {G C}

/-- The action preserves the Frobenius–Perron dimension from composition factors. -/
theorem compositionFPDim_act [Fintype (SimpleClass C)] (g : G) (X : C) :
    (compositionPositiveBasis k).fpDim (of ((act C g).obj X)) =
      (compositionPositiveBasis k).fpDim (of X) := by
  let : IsTensorFunctor k (act C g) := { exactSeq := fun _ h => h.map_of_exact _ }
  exact (IsTensorFunctor.toQuasiTensorStructure k (act C g)).fpDim_map k X

attribute [local instance] isTensorCategory

/-- The forgetful functor preserves FP dimensions even when equivariant
objects are not semisimple. For finite groups, `finiteSimpleClasses` supplies
the second finiteness hypothesis from the first. -/
theorem compositionFPDim_forget [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (EquivariantObject G C))] (Y : EquivariantObject G C) :
    (compositionPositiveBasis k).fpDim (of Y.obj) =
      (compositionPositiveBasis k).fpDim (of Y) := by
  let : IsTensorFunctor k (forget G C) := { exactSeq := fun _ h => h.map_of_exact _ }
  exact (IsTensorFunctor.toQuasiTensorStructure k (forget G C)).fpDim_map k Y

/-- Induction multiplies FP dimension by the order of the acting group.
This remains valid when the characteristic divides the order. -/
theorem compositionFPDim_induction [Finite G] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (EquivariantObject G C))] (X : C) :
    (compositionPositiveBasis k).fpDim (of ((induction G C).obj X)) =
      Nat.card G * (compositionPositiveBasis k).fpDim (of X) := by
  let := Fintype.ofFinite G
  rw [← compositionFPDim_forget k]
  change (compositionPositiveBasis k).fpDim (of (⨁ orbit G X)) = _
  rw [of_biproduct, map_sum]
  simp only [orbit, compositionFPDim_act, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]

end Tensor

end EquivariantObject
end CatLib
