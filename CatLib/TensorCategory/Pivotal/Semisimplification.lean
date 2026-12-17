/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:44:25 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.TraceQuotient
public import CatLib.TensorCategory.Pivotal.SphericalQuotient
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import CatLib.CategoryTheory.Abelian.SemisimpleLength

/-! # Semisimplification of a spherical tensor category

Etingof–Ostrik, *On semisimplification of tensor categories*, Proposition 2.4.
The category structure is the actual trace quotient. Its tensor is the one
induced by the projection, while the equivalence with graded spaces is linear.
Finiteness of the set of surviving indecomposables is a separate condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalStructure
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [TensorCategory k C] (p : PivotalStructure C) (hs : p.IsTraceSpherical)
local notation "T" => p.cyclicTrace k
local notation "Q" => CyclicTrace.Quot (p.cyclicTrace k)

variable [Small.{u} (CyclicTrace.Label (p.cyclicTrace k))]

include hs in
/-- The inherited structures exhibit the trace quotient as a tensor category.
The scalar map on the unit is bijective because `tr a = a` on `End (𝟙_ C)`. -/
theorem semisimplification_isTensor :
    letI := p.trace_tensorStable k hs
    letI := (T).abelian
    IsTensorCategory k Q := by
  let := p.trace_tensorStable k hs
  let := (T).abelian
  have localFinite : LocallyFinite k Q := {
    hom_finite := fun X Y => FiniteDimensional.of_injective
      ((T).gradedEquivalence.functor.mapLinearMap k) (T).gradedEquivalence.functor.map_injective
    finite_length := fun X => ((T).semisimple X).hasFiniteLength }
  refine { localFinite, (inferInstance : MonoidalLinear k Q) with unit_scalars := ?_ }
  let I := 𝟙_ C
  have unit : Function.Bijective (algebraMap k (End I)) :=
    IsTensorCategory.unit_scalars (k := k) (C := C)
  let m : End I → End (𝟙_ Q) := fun a => End.of ((T).project.map a.asHom)
  have hm : Function.Bijective m := by
    constructor
    · intro a b h
      have eq : (T).relation a.asHom b.asHom :=
        (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp (congrArg End.asHom h)
      have e := eq (𝟙 I)
      rw [Category.comp_id, Category.comp_id] at e
      change p.leftTrace a.asHom = p.leftTrace b.asHom at e
      exact End.ext (by rwa [leftTrace_on_unit, leftTrace_on_unit] at e)
    · intro a
      obtain ⟨f,h⟩ := (T).project.map_surjective (X := I) (Y := I) a.asHom
      exact ⟨End.of f, End.ext h⟩
  have eq : ⇑(algebraMap k (End (𝟙_ Q))) = m ∘ (algebraMap k (End I)) := by
    funext a
    apply End.ext
    change a • 𝟙 ((T).project.obj I) = (T).project.map (a • 𝟙 I)
    rw [(T).project.map_smul, (T).project.map_id]
  rw [eq]
  exact hm.comp unit

include hs in
/-- The projected spherical tensor category `C / N` has finite semisimple
decompositions, even if the set of surviving classes is infinite. -/
@[instance_reducible] def semisimplification : TensorCategory k Q := by
  letI := p.trace_tensorStable k hs
  letI := (T).abelian
  letI := p.semisimplification_isTensor k hs
  exact TensorCategory.ofExisting k Q

/-- With the quotient tensor structure, every object is a finite sum of simples. -/
theorem semisimplification_semisimple :
    letI := p.semisimplification k hs
    ∀ X : Q, IsFiniteSemisimple X :=
  (T).semisimple

/-- Fusion is equivalent to finiteness of the surviving indecomposable classes. -/
theorem semisimplification_fusion_iff :
    letI := p.semisimplification k hs
    IsFusionCategory k Q ↔ Finite (T).Label := by
  let := p.semisimplification k hs
  constructor
  · intro h
    let : Finite (SimpleClass Q) := h.toIsMultifusionCategory.toFiniteAbelianCategory.finite_simples
    exact Finite.of_injective _ (T).simpleEquiv.injective
  · intro h
    have := Finite.of_surjective _ (T).simpleEquiv.surjective
    exact IsFusionCategory.ofSemisimple k Q (T).semisimple
      (IsTensorCategory.unit_scalars (k := k) (C := Q))

end CatLib.PivotalStructure
