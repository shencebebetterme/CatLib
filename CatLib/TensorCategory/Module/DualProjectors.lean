/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:55:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitEnd
public import CatLib.TensorCategory.Module.UnitProjectors
public import CatLib.TensorCategory.Module.ExactDual
public import CatLib.TensorCategory.Module.Irreducible

/-! # Simple projectors onto the indecomposable components (EGNO 7.12.6) -/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

private theorem simpleProjectors {k : Type*} [Field k] {D : Type*} [Category* D]
    [FiniteMultitensorCategory k D] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : End (𝟙_ D) ≃ₐ[k] (ι → k)) :
    ∃ (V : ι → D) (a : 𝟙_ D ≅ ⨁ V), (∀ j, Simple (V j)) ∧
      ∀ j, a.hom ≫ biproduct.π V j ≫ biproduct.ι V j ≫ a.inv =
        (MultiringCategory.coordinate e j).asHom :=
  MultiringCategory.exists_simple_projectors e

universe u v w
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (h : IsExactModuleAction C M)

local notation "D" => DualModuleCategory C M k
local notation "O" => ActionOrbit k h

omit [IsAlgClosed k] in
/-- There are only finitely many indecomposable components. -/
theorem finite_orbits : Finite O := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := M)
  infer_instance

/-- The identity is a direct sum of simple functors, labelled by the indecomposable
components of M. The j-th projector is the identity on that component and zero on the
others, including on objects that are not semisimple. -/
theorem unit_projectors :
    letI := finiteMultitensorOfExact k h
    letI := finite_orbits k h
    ∃ (V : O → D) (a : 𝟙_ D ≅ ⨁ V), (∀ j, Simple (V j)) ∧
      ∀ (j l : O) {X : M}, actionComponent k h l X →
        (a.hom ≫ biproduct.π V j ≫ biproduct.ι V j ≫ a.inv).unmop.hom.hom.app X =
          if j = l then 𝟙 X else 0 := by
  let d := finiteMultitensorOfExact k h
  let := finite_orbits k h
  let := Fintype.ofFinite O
  obtain ⟨V, a, hs, hp⟩ := @simpleProjectors k _ D _ d O _ _ (unitEndEquiv k h)
  refine ⟨V, a, hs, fun j l X hx => ?_⟩
  rw [hp, MultiringCategory.coordinate, unitEndEquiv_symm_app k h _ l hx]
  by_cases eq : j = l
  · subst j
    simp
  · simp [eq, Ne.symm eq]

omit [FiniteAbelianCategory k M] in
include h in
/-- For a nonzero indecomposable module, evaluation at the unique orbit
identifies endomorphisms of the unit with scalars. -/
theorem unit_scalars_of_indecomposable [Nonempty (SimpleClass M)]
    (hi : IsIndecomposableModuleCategory k C M) :
    Function.Bijective (algebraMap k (End (𝟙_ D))) := by
  let o : O := Quotient.mk _ (Classical.arbitrary (SimpleClass M))
  have uni (a b : O) : a = b := by
    induction a, b using Quotient.inductionOn₂ with
    | _ i j => exact Quotient.sound (hi.reachable k h i j)
  let e := unitEndEquiv k h
  constructor
  · intro x y hxy
    simpa using congrFun (congrArg e hxy) o
  · intro a
    refine ⟨e a o, e.injective ?_⟩
    ext l
    rw [AlgEquiv.commutes, uni l o]
    rfl

/-- The dual of a nonzero indecomposable finite exact module category is finite tensor. -/
@[instance_reducible] def finiteTensorOfExact (h : IsExactModuleAction C M) [Nonempty (SimpleClass M)]
    (hi : IsIndecomposableModuleCategory k C M) : FiniteTensorCategory k D := by
  let d := finiteMultitensorOfExact k h
  letI := d.toMultitensorCategory.toIsMultitensorCategory
  exact { toFiniteMultitensorCategory := d
          toIsTensorCategory := { unit_scalars := unit_scalars_of_indecomposable k h hi } }

end CatLib.DualModuleCategory
