/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:22:17 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Dimension.Translate
public import CatLib.TwoCategory.Structural.Dimension.Invariance
public import CatLib.TwoCategory.Structural.Dimension.Bounds
public import CatLib.TwoCategory.Strong

/-! # Dimension formulas for fusion Gray monoids

Translation by a tensor-invertible object identifies its loops with
those of the unit. If every component admits such a representative, the
dimension is `|π₀| / dim(Ω)`. In the bosonic strongly fusion case the
denominator is one. We keep the hypothesis about representatives explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

/-- A two-sided tensor inverse is required only up to object equivalence. -/
def HasTensorInverse (G : MonoidStructure B) (A : B) : Prop :=
  ∃ A' : B, Nonempty (Bicategory.Equivalence (G.tensor.obj (A',A)) G.unit) ∧
    Nonempty (Bicategory.Equivalence (G.tensor.obj (A,A')) G.unit)

theorem HasTensorInverse.translation {A : B} (h : HasTensorInverse G A) :
    IsBiequivalence (leftTensor G A) := by
  obtain ⟨A', ⟨e⟩, ⟨d⟩⟩ := h
  exact leftTensor_isBiequivalence G e d

/-- Both witnesses of invertibility can be transported along an object equivalence. -/
theorem HasTensorInverse.of_equivalence {A X : B} (h : HasTensorInverse G A)
    (e : Bicategory.Equivalence A X) : HasTensorInverse G X := by
  obtain ⟨A', ⟨l⟩, ⟨r⟩⟩ := h
  exact ⟨A', ⟨chain (reverse (mapEquivalence (leftTensor G A') e)) l⟩,
    ⟨chain (reverse (mapEquivalence (rightTensor G A') e)) r⟩⟩

/-- The concrete translation functor on loops, with its target changed
along the strict right unit law `A ⊗ I = A`. -/
def translateLoops (G : MonoidStructure B) (A : B) :
    EndMonoidal G.unit ⥤ EndMonoidal A :=
  onEnd (leftTensor G A) G.unit ⋙ changeBase (G.right_obj A)

instance translateLoopsMonoidal (A : B) : (translateLoops G A).Monoidal := by
  unfold translateLoops
  infer_instance

/-- Tensoring on the left by `A` transports loops on the unit to loops on `A`. -/
def HasTensorInverse.loopEquivalence {A : B} (h : HasTensorInverse G A) :
    EndMonoidal G.unit ≌ EndMonoidal A := by
  letI : (onEnd (leftTensor G A) G.unit).IsEquivalence := h.translation.onHom G.unit G.unit
  letI : (translateLoops G A).IsEquivalence := by unfold translateLoops; infer_instance
  exact (translateLoops G A).asEquivalence

instance HasTensorInverse.loopEquivalenceMonoidal {A : B} (h : HasTensorInverse G A) :
    h.loopEquivalence.functor.Monoidal :=
  inferInstanceAs (translateLoops G A).Monoidal

variable {k : Type*} [Field k] [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]

/-- The linear tensor equivalence on loops induced by translation makes
every invertible object of a fusion Gray monoid simple. -/
theorem HasTensorInverse.simple {A : B} (h : HasTensorInverse G A) (f : IsFusion k G) :
    SimpleObject A := by
  let E : Biequivalence B B := ⟨leftTensor G A, h.translation⟩
  have s := (E.simpleObject_iff G.unit).mp f.simple
  change SimpleObject (G.tensor.obj (A,G.unit)) at s
  rwa [G.right_obj] at s

omit [Strict B] in
theorem changeBaseLinear (k : Type*) [Field k] [∀ X Y : B, Linear k (X ⟶ Y)]
    {X Y : B} (e : X = Y) : (changeBase e).Linear k := by
  subst Y
  exact inferInstanceAs ((𝟭 (EndMonoidal X)).Linear k)

theorem HasTensorInverse.loopEquivalenceLinear {A : B} (h : HasTensorInverse G A)
    (f : TensorLinear k G) : h.loopEquivalence.functor.Linear k := by
  let : (onEnd (leftTensor G A) G.unit).Linear k := f.left_linear A G.unit G.unit
  let := changeBaseLinear (B := B) k (G.right_obj A)
  change (translateLoops G A).Linear k
  unfold translateLoops
  infer_instance

/-- Every invertible object of a strongly fusion Gray monoid has just
one simple loop up to isomorphism, over the original ground field. -/
theorem HasTensorInverse.rank_one {A : B} (h : HasTensorInverse G A) (f : IsStronglyFusion k G) :
    Subsingleton (SimpleClass (A ⟶ A)) := by
  let := f.omega_unique
  exact (SimpleClass.equivOfEquivalence h.loopEquivalence).symm.injective.subsingleton

variable [IsAlgClosed k]

/-- The equivalence on loops preserves categorical dimension. -/
theorem HasTensorInverse.loopDim_eq {A : B} (h : HasTensorInverse G A) (f : IsFusion k G) :
    letI := f.finite
    letI := f.simple
    letI := h.simple f
    loopDim k A = loopDim k G.unit := by
  let := f.finite
  let := f.simple
  let := h.simple f
  let := endFusion k G.unit
  let := endFusion k A
  let := h.loopEquivalenceLinear f.linear
  exact (FusionCategory.intrinsicDim_equivalence (k := k) h.loopEquivalence).symm

/-- An invertible representative determines every linked simple with rank-one
unit loops. No classification of strongly fusion 2-categories is assumed. -/
theorem HasTensorInverse.equivalent {A X : B} (h : HasTensorInverse G A)
    (f : IsStronglyFusion k G) [SimpleObject X] (e : Linked A X) :
    Nonempty (Bicategory.Equivalence A X) := by
  let := f.finite
  let := h.simple f.toIsFusion
  exact e.equivalent_of_rank_one k (h.rank_one f)

/-- In the bosonic strong case, checking invertibility on one simple
representative of each component suffices. -/
theorem IsStronglyFusion.all_invertible_iff (f : IsStronglyFusion k G) :
    (∀ X : B, SimpleObject X → HasTensorInverse G X) ↔
      ∀ X : B, SimpleObject X → ∃ A, HasTensorInverse G A ∧ Linked A X := by
  constructor
  · exact fun h X s => ⟨X, h X s, 𝟙 X, Simple.not_isZero _⟩
  · intro h X s
    obtain ⟨A, hA, l⟩ := h X s
    exact hA.of_equivalence (hA.equivalent f l).some

variable [CharZero k]

theorem IsFusion.dimension_ne_zero (f : IsFusion k G) :
    letI := f.finite
    dimension k B ≠ 0 := by
  let := f.finite
  let := f.simple
  let : Nonempty (Components k B) := ⟨componentOf k G.unit⟩
  exact TwoCategory.dimension_ne_zero k B

/-- One invertible representative per component suffices for the common
denominator formula. The formula also applies outside the strongly fusion case. -/
theorem IsFusion.dimension_of_invertibles (f : IsFusion k G)
    (h : ∀ X : B, SimpleObject X → ∃ A, HasTensorInverse G A ∧ Linked A X) :
    letI := f.finite
    letI := f.simple
    dimension k B = (Nat.card (Components k B) : k) / loopDim k G.unit := by
  let := f.finite
  let := f.simple
  apply dimension_of_constant
  intro X s
  obtain ⟨A, ha, l⟩ := h X s
  let := ha.simple f
  exact (l.loopDim_eq k).symm.trans (ha.loopDim_eq f)

/-- The unit loop category has dimension one, so the upper bound is attained. -/
theorem IsStronglyFusion.dimension_of_invertibles (f : IsStronglyFusion k G)
    (h : ∀ X : B, SimpleObject X → ∃ A, HasTensorInverse G A ∧ Linked A X) :
    letI := f.finite
    dimension k B = Nat.card (Components k B) := by
  let := f.finite
  let := f.simple
  rw [f.toIsFusion.dimension_of_invertibles h,
    (loopDim_eq_one_iff k G.unit).mpr f.omega_unique, div_one]

/-- Connected strongly fusion Gray monoids have dimension one. -/
theorem IsStronglyFusion.dimension_of_connected (f : IsStronglyFusion k G) (h : Connected B) :
    letI := f.finite
    dimension k B = 1 := by
  let := f.finite
  let := f.simple
  rw [TwoCategory.dimension_of_connected k B h G.unit,
    (loopDim_eq_one_iff k G.unit).mpr f.omega_unique, inv_one]

/-- In a connected fusion Gray monoid the higher dimension detects
bosonic strong fusion directly. -/
theorem IsFusion.dimension_eq_one_iff_stronglyFusion (f : IsFusion k G) (h : Connected B) :
    letI := f.finite
    dimension k B = 1 ↔ IsStronglyFusion k G := by
  let := f.finite
  let := f.simple
  rw [TwoCategory.dimension_of_connected k B h G.unit, inv_eq_one,
    loopDim_eq_one_iff, f.stronglyFusion_iff_subsingleton]

end CatLib.TwoCategory.Gray
