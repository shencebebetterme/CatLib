/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:24:03 +08:00
-/
module

public import CatLib.HopfAlgebra.SkewPrimitiveExtensions
public import CatLib.HopfAlgebra.SkewPrimitiveFiltration
public import CatLib.HopfAlgebra.FiniteComodule
public import Mathlib.Algebra.DirectSum.Module

/-! # Independence of skew-primitive summands (EGNO 1.13.6)

For any coalgebra, quotient by the span of its grouplikes. Contracting the
two legs of the coproduct against coordinate functionals isolates the
ordered pair of grouplikes of a skew primitive. In particular the reduced
skew-primitive spaces form a direct sum, even in infinite dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.TaftWilson
open Coalgebra (skewPrimitive)
open GrouplikeExtension TensorProduct
open scoped DirectSum Classical

variable (k C : Type*) [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The span of all grouplike elements. For a pointed coalgebra this is
the coradical. -/
def groupLikeSpan : Submodule k C :=
  Submodule.span k (Set.range (fun g : GroupLike k C => g.val))

local notation "U" => groupLikeSpan k C
local notation "I" => GroupLike k C × GroupLike k C
local notation "P" => (fun p : I => Parameters (Prod.fst p) (Prod.snd p))

variable {k C}

theorem groupLike_mem (g : GroupLike k C) : g.val ∈ U :=
  Submodule.subset_span ⟨g, rfl⟩

@[simp] theorem mkQ_groupLike (g : GroupLike k C) : (U).mkQ g.val = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (groupLike_mem g)

/-- Inclusion of one reduced skew-primitive space in the ambient quotient. -/
def parameterMap (g h : GroupLike k C) : Parameters g h →ₗ[k] C ⧸ U :=
  (trivialLine g h).mapQ (U) (skewPrimitive k g.val h.val).subtype (by
    intro x hx
    have le : k ∙ (g.val - h.val) ≤ U :=
      (Submodule.span_singleton_le_iff_mem _ (U)).mpr ((U).sub_mem (groupLike_mem g) (groupLike_mem h))
    exact le hx)

@[simp] theorem parameterMap_mk (g h : GroupLike k C) (x : skewPrimitive k g.val h.val) :
    parameterMap g h (Submodule.Quotient.mk x) = (U).mkQ x.val := rfl

variable (k C)

/-- The natural map in the directness assertion of the Taft–Wilson theorem. -/
def directSumMap : (⨁ p : I, Parameters p.1 p.2) →ₗ[k] C ⧸ U :=
  DirectSum.toModule k (I) _ (fun p => parameterMap p.1 p.2)

variable {k C}

@[simp] theorem directSumMap_lof (p : I) (x : Parameters p.1 p.2) :
    directSumMap k C (DirectSum.lof k (I) (P) p x) = parameterMap p.1 p.2 x :=
  DirectSum.toModule_lof _ _ _

/-- On the summand indexed by `(g,h)`, send the class of `x` to the class
of the very same element of `C` modulo the span of grouplikes. -/
theorem directSumMap_lof_mk (g h : GroupLike k C) (x : skewPrimitive k g.val h.val) :
    directSumMap k C (DirectSum.lof k (I) (P) (g, h) (Submodule.Quotient.mk x)) =
      (U).mkQ x.val := by
  rw [directSumMap_lof]
  rfl

private def left (g : GroupLike k C) : C →ₗ[k] C :=
  contractLeft C (groupLikeDelta g).ofConv ∘ₗ Coalgebra.comul

private def right (g : GroupLike k C) : C →ₗ[k] C :=
  finiteRational.contract C (groupLikeDelta g).ofConv ∘ₗ Coalgebra.comul

/-- On the span of grouplikes, contraction on either side is the ordinary
coordinate projection onto the selected grouplike. -/
private theorem project_span (g : GroupLike k C) (f : C →ₗ[k] C)
    (hf : ∀ a : GroupLike k C, f a.val = (groupLikeDelta g).ofConv a.val • a.val)
    {x : C} (hx : x ∈ U) : f x = (groupLikeDelta g).ofConv x • g.val := by
  refine Submodule.span_induction (p := fun x _ => f x = (groupLikeDelta g).ofConv x • g.val)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    rw [hf, groupLikeDelta_apply]
    split
    · subst a
      rfl
    · simp
  · simp
  · intro x y _ _ ih ih'
    rw [map_add, map_add, ih, ih', add_smul]
  · intro r x _ ih
    rw [map_smul, map_smul, ih, smul_eq_mul, mul_smul]

private theorem left_span (g : GroupLike k C) {x : C} (hx : x ∈ U) :
    left g x = (groupLikeDelta g).ofConv x • g.val :=
  project_span g (left g) (fun a => by simp [left, a.isGroupLikeElem_val.comul_eq_tmul_self]) hx

private theorem right_span (g : GroupLike k C) {x : C} (hx : x ∈ U) :
    right g x = (groupLikeDelta g).ofConv x • g.val :=
  project_span g (right g) (fun a => by simp [right, a.isGroupLikeElem_val.comul_eq_tmul_self]) hx

/-- The only `(g,h)`-skew primitives in the span of the grouplikes are
the multiples of `g - h`. This also handles `g = h`. -/
theorem mem_groupLikeSpan_iff (g h : GroupLike k C) (x : skewPrimitive k g.val h.val) :
    x.val ∈ U ↔ x.val ∈ k ∙ (g.val - h.val) := by
  constructor
  · intro hx
    have eq := left_span g hx
    simp only [left, LinearMap.comp_apply, x.property.comul_eq_tmul_add_tmul, map_add,
      contractLeft_tmul, groupLikeDelta_apply, ite_true, one_smul] at eq
    exact Submodule.mem_span_singleton.mpr
      ⟨(groupLikeDelta g).ofConv x.val, by rw [smul_sub, ← eq, add_sub_cancel_right]⟩
  · intro hx
    exact (Submodule.span_singleton_le_iff_mem _ (U)).mpr
      ((U).sub_mem (groupLike_mem g) (groupLike_mem h)) hx

theorem parameterMap_injective (g h : GroupLike k C) : Function.Injective (parameterMap g h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [parameterMap_mk]
  exact fun hx => (Submodule.Quotient.mk_eq_zero _).mpr
    ((mem_groupLikeSpan_iff g h x).mp ((Submodule.Quotient.mk_eq_zero _).mp hx))

private def projectLeft (g : GroupLike k C) : (C ⧸ U) →ₗ[k] C ⧸ U :=
  (U).mapQ (U) (left g) (by
    intro x hx
    change left g x ∈ U
    rw [left_span g hx]
    exact (U).smul_mem _ (groupLike_mem g))

private def projectRight (g : GroupLike k C) : (C ⧸ U) →ₗ[k] C ⧸ U :=
  (U).mapQ (U) (right g) (by
    intro x hx
    change right g x ∈ U
    rw [right_span g hx]
    exact (U).smul_mem _ (groupLike_mem g))

private theorem projectLeft_apply (g a b : GroupLike k C) (y : Parameters a b) :
    projectLeft g (parameterMap a b y) =
      (groupLikeDelta g).ofConv a.val • parameterMap a b y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change (U).mkQ (left g x.val) = _ • (U).mkQ x.val
  simp only [left, LinearMap.comp_apply, x.property.comul_eq_tmul_add_tmul,
    map_add, contractLeft_tmul, map_smul, mkQ_groupLike, smul_zero, add_zero]

private theorem projectRight_apply (h a b : GroupLike k C) (y : Parameters a b) :
    projectRight h (parameterMap a b y) =
      (groupLikeDelta h).ofConv b.val • parameterMap a b y := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change (U).mkQ (right h x.val) = _ • (U).mkQ x.val
  simp only [right, LinearMap.comp_apply, x.property.comul_eq_tmul_add_tmul,
    map_add, finiteRational.contract_tmul, map_smul, mkQ_groupLike, smul_zero, zero_add]

private theorem isolate (p : I) :
    (projectRight p.2) ∘ₗ (projectLeft p.1) ∘ₗ directSumMap k C =
      parameterMap p.1 p.2 ∘ₗ DirectSum.component k (I) (P) p := by
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro y
  simp only [LinearMap.comp_apply, directSumMap_lof, projectLeft_apply, map_smul,
    projectRight_apply, groupLikeDelta_apply]
  by_cases e : q = p
  · subst q
    simp
  · rw [DirectSum.component.of, dite_eq_right e, map_zero]
    by_cases h : q.1 = p.1
    · have h' : q.2 ≠ p.2 := fun h' => e (Prod.ext h h')
      simp [h']
    · simp [h]

variable (k C)

/-- EGNO 1.13.6, directness of the Taft–Wilson sum. No pointedness or
finite dimensionality is needed for independence in the ambient quotient. -/
theorem directSumMap_injective : Function.Injective (directSumMap k C) := by
  intro x y eq
  apply DirectSum.ext_component k
  intro p
  apply parameterMap_injective p.1 p.2
  change (parameterMap p.1 p.2 ∘ₗ DirectSum.component k (I) (P) p) x =
    (parameterMap p.1 p.2 ∘ₗ DirectSum.component k (I) (P) p) y
  rw [← isolate, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, eq]

end CatLib.TaftWilson
