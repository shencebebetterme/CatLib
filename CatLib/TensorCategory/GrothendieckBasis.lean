/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:55:24 +08:00
-/
module
public import CatLib.CategoryTheory.Semisimple.CompositionMultiplicity
public import CatLib.CategoryTheory.Abelian.SeriesCriteria

public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The simple basis of a multiring category (EGNO §4.5)

Left tensor product acts on the free abelian group of simple classes by
composition multiplicities. Biexactness makes this a representation of
the ring presented by objects and short exact sequences. Evaluating at
the tensor unit recovers the coordinates of each class in that basis.
Neither semisimplicity nor finiteness of the set of simples is required.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
open scoped Classical ZeroObject
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]

section
variable [LocallyFinite k C]

/-- A zero object has the empty composition series. -/
theorem objectGrothendieckClass_zero {X : C} (h : IsZero X) :
    objectGrothendieckClass k X = 0 := by
  rw [objectGrothendieckClass_eq k (.zero h)]
  simp [ObjectCompositionSeries.toGrothendieckGroup, ObjectCompositionSeries.factors]

/-- A simple object of class `i` has coordinate vector `eᵢ`. -/
theorem objectGrothendieckClass_simple (X : C) [Simple X] :
    objectGrothendieckClass k X = Finsupp.single (SimpleClass.of X) 1 := by
  rw [objectGrothendieckClass_eq k (.singleton X)]
  simp [ObjectCompositionSeries.toGrothendieckGroup, ObjectCompositionSeries.singleton,
    ObjectCompositionSeries.factors]

/-- Linear maps out of the free group are determined by their values on objects. -/
theorem objectGrothendieckClass_ext {M : Type*} [AddCommGroup M] [Module ℤ M]
    {f g : GrothendieckGroup C →ₗ[ℤ] M}
    (h : ∀ X, f (objectGrothendieckClass k X) = g (objectGrothendieckClass k X)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro i n
  have e := h i.rep
  rw [objectGrothendieckClass_simple, SimpleClass.of_rep] at e
  rw [← Finsupp.smul_single_one i n, f.map_smul, g.map_smul, e]

end

namespace GrothendieckRing
variable [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]

local notation "K" => GrothendieckGroup C
local notation "cl" => objectGrothendieckClass k

/-- The endomorphism whose column `i` records the factors of `X ⊗ i.rep`. -/
def tensorOperator (X : C) : Module.End ℤ K :=
  Finsupp.linearCombination ℤ fun i : SimpleClass C => cl (X ⊗ i.rep)

/-- Exactness of left tensor product extends the column formula to any object. -/
theorem tensorOperator_class (X Y : C) :
    tensorOperator k X (cl Y) = cl (X ⊗ Y) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) Y
  induction s with
  | zero h =>
    rw [objectGrothendieckClass_zero k h, map_zero]
    exact (objectGrothendieckClass_zero k ((tensorLeft X).map_isZero h)).symm
  | snoc S h simple prev ih =>
    have add := objectGrothendieckClass_shortExact k (S.map (tensorLeft X))
      (MultiringCategory.exact_left (k := k) X S h)
    change cl (X ⊗ S.X₂) = cl (X ⊗ S.X₁) + cl (X ⊗ S.X₃) at add
    rw [objectGrothendieckClass_shortExact k S h, map_add, ih, add,
      objectGrothendieckClass_simple k S.X₃]
    congr 1
    simp only [tensorOperator, Finsupp.linearCombination_single, one_smul]
    exact objectGrothendieckClass_iso k ((Iso.refl X) ⊗ᵢ (SimpleClass.repOfIso S.X₃))

/-- Left tensor product defines the regular representation on simple coordinates. -/
def regularAction : GrothendieckRing C →+* Module.End ℤ K :=
  lift (tensorOperator k) (by
    intro X Y e
    apply objectGrothendieckClass_ext k
    intro Z
    rw [tensorOperator_class, tensorOperator_class]
    exact objectGrothendieckClass_iso k (e ⊗ᵢ Iso.refl Z)) (by
    intro S h
    apply objectGrothendieckClass_ext k
    intro Z
    rw [LinearMap.add_apply, tensorOperator_class, tensorOperator_class, tensorOperator_class]
    exact objectGrothendieckClass_shortExact k (S.map (tensorRight Z))
      (MultiringCategory.exact_right (k := k) Z S h)) (by
    intro X Y
    apply objectGrothendieckClass_ext k
    intro Z
    rw [Module.End.mul_apply, tensorOperator_class, tensorOperator_class, tensorOperator_class]
    exact objectGrothendieckClass_iso k (α_ X Y Z)) (by
    apply objectGrothendieckClass_ext k
    intro X
    rw [Module.End.one_apply, tensorOperator_class]
    exact objectGrothendieckClass_iso k (λ_ X))

@[simp] theorem regularAction_of (X : C) :
    regularAction k (of X) = tensorOperator k X := lift_of ..

/-- Interpret a finitely supported family of integers as a virtual sum
of the corresponding simple objects in the exact-sequence presentation. -/
def ofCoordinates : K →ₗ[ℤ] GrothendieckRing C :=
  Finsupp.linearCombination ℤ fun i : SimpleClass C => of i.rep

@[simp] theorem ofCoordinates_class (X : C) :
    ofCoordinates (cl X) = of X := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | @zero Z hz =>
    let S := ShortComplex.mk (0 : Z ⟶ Z) (0 : Z ⟶ Z) (by simp)
    have h := (ShortComplex.Splitting.ofIsZero S hz hz hz).shortExact
    have e : of Z = of Z + of Z := of_shortExact S h
    rw [objectGrothendieckClass_zero k hz, map_zero, add_eq_left.mp e.symm]
  | snoc S h simple prev ih =>
    rw [objectGrothendieckClass_shortExact k S h, map_add, ih, of_shortExact S h,
      objectGrothendieckClass_simple k S.X₃]
    simp only [ofCoordinates, Finsupp.linearCombination_single, one_smul,
      of_iso (SimpleClass.repOfIso S.X₃)]

include k in
/-- Intertwining with left multiplication on the exact-sequence presentation. -/
theorem ofCoordinates_regularAction (r : GrothendieckRing C) (x : K) :
    ofCoordinates (regularAction k r x) = r * ofCoordinates x := by
  induction r using GrothendieckRing.induction_on generalizing x with
  | neg_one => simp
  | of X =>
    change ofCoordinates (regularAction k (of X) x) = of X * ofCoordinates x
    have e : ofCoordinates.comp (tensorOperator k X) =
        (LinearMap.mul ℤ _ (of X)).comp ofCoordinates := by
      apply objectGrothendieckClass_ext k
      intro Y
      simp [tensorOperator_class]
    rw [regularAction_of]
    exact DFunLike.congr_fun e x
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]
  | mul a b ha hb => simp only [map_mul, Module.End.mul_apply, ha, hb, mul_assoc]

/-- The simple coordinates of a ring element are obtained by acting on the
class of the unit. This is inverse to the linear combination of simples. -/
def coordinates : GrothendieckRing C ≃ₗ[ℤ] K :=
  LinearEquiv.symm (LinearEquiv.ofBijective ofCoordinates (by
    have left : ∀ x : K, regularAction k (ofCoordinates x) (cl (𝟙_ C)) = x := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [ha, hb]
      | single i n =>
        have eq := objectGrothendieckClass_iso k (ρ_ i.rep)
        simp [ofCoordinates, tensorOperator_class, eq, objectGrothendieckClass_simple]
    refine ⟨Function.LeftInverse.injective (g := fun r => regularAction k r (cl (𝟙_ C))) left, ?_⟩
    intro r
    exact ⟨regularAction k r (cl (𝟙_ C)), by rw [ofCoordinates_regularAction,
      ofCoordinates_class, of_unit, mul_one]⟩))

@[simp] theorem coordinates_of (X : C) : coordinates k (of X) = cl X := by
  apply (coordinates k).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact (ofCoordinates_class k X).symm

/-- The simple basis of the universal Grothendieck ring of a multiring category. -/
def compositionBasis : Module.Basis (SimpleClass C) ℤ (GrothendieckRing C) :=
  ⟨coordinates k⟩

@[simp] theorem compositionBasis_apply (i : SimpleClass C) :
    compositionBasis k i = of i.rep := by
  apply (compositionBasis k).repr.injective
  rw [Module.Basis.repr_self]
  change _ = coordinates k (of i.rep)
  rw [coordinates_of, objectGrothendieckClass_simple, SimpleClass.of_rep]

/-- The coordinate of `i` in the class of `X` is the composition
multiplicity `[X : i]`, calculated using any series of `X`. -/
theorem coordinates_count {X : C} (s : ObjectCompositionSeries X) (i : SimpleClass C) :
    coordinates k (of X) i = (s.factors.count i : ℤ) := by
  rw [coordinates_of, objectGrothendieckClass_eq k s]
  induction s with
  | zero => simp [ObjectCompositionSeries.toGrothendieckGroup, ObjectCompositionSeries.factors]
  | snoc S ex simple prev ih =>
    by_cases h : SimpleClass.of S.X₃ = i
    · simp [ObjectCompositionSeries.factors, h, ih, add_comm]
    · simp [ObjectCompositionSeries.factors, Ne.symm h, ih]

/-- The basis coordinates of an object are its intrinsic composition multiplicities. -/
theorem compositionBasis_repr_of (X : C) (i : SimpleClass C) :
    (compositionBasis k).repr (of X) i = (LocallyFinite.multiplicity k X i : ℤ) := by
  change coordinates k (of X) i = _
  have := (LocallyFinite.finite_length (k := k) X).isArtinianObject
  have := (LocallyFinite.finite_length (k := k) X).isNoetherianObject
  exact coordinates_count k (HasFiniteLength.of_chain_conditions X).some i

/-- The multiplication of EGNO §4.5 on finitely supported integral
combinations of the simples, transported through their coordinate map. -/
def compositionMul : K →ₗ[ℤ] K →ₗ[ℤ] K :=
  let e := coordinates (C := C) k
  LinearMap.mk₂ ℤ (fun x y => e (e.symm x * e.symm y))
    (by intros; simp [add_mul]) (by intros; rw [e.symm.map_smul, smul_mul_assoc, e.map_smul])
    (by intros; simp [mul_add]) (by intros; rw [e.symm.map_smul, mul_smul_comm, e.map_smul])

/-- The product of two object classes is the class of their tensor product. -/
theorem compositionMul_class (X Y : C) :
    compositionMul k (cl X) (cl Y) = cl (X ⊗ Y) := by
  change coordinates k ((coordinates k).symm _ * (coordinates k).symm _) = _
  rw [← coordinates_of k X, ← coordinates_of k Y, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, ← of_tensor, coordinates_of]

/-- The coefficient at `l` in `eᵢ * eⱼ` is `[i.rep ⊗ j.rep : l]`. -/
theorem compositionMul_single (i j l : SimpleClass C)
    (s : ObjectCompositionSeries (i.rep ⊗ j.rep)) :
    compositionMul k (Finsupp.single i 1) (Finsupp.single j 1) l = (s.factors.count l : ℤ) := by
  have rep (a : SimpleClass C) : cl a.rep = Finsupp.single a 1 := by
    rw [objectGrothendieckClass_simple, SimpleClass.of_rep]
  rw [← rep i, ← rep j, compositionMul_class, ← coordinates_of]
  exact coordinates_count k s l

/-- EGNO 4.5.1. Composition-factor multiplication is associative
for every multiring category, including those of infinite rank. -/
theorem compositionMul_assoc (x y z : K) :
    compositionMul k (compositionMul k x y) z =
      compositionMul k x (compositionMul k y z) := by
  let e := coordinates (C := C) k
  change e (e.symm (e (e.symm x * e.symm y)) * e.symm z) =
    e (e.symm x * e.symm (e (e.symm y * e.symm z)))
  rw [e.symm_apply_apply, e.symm_apply_apply, mul_assoc]

/-- The simple basis has nonnegative multiplication and unit coefficients. -/
def compositionPositiveBasis : PositiveBasis (SimpleClass C) (GrothendieckRing C) where
  basis := compositionBasis k
  mul_nonneg i j l := by
    rw [compositionBasis_apply, compositionBasis_apply, ← of_tensor]
    change 0 ≤ coordinates k _ l
    rw [coordinates_count k (LocallyFinite.finite_length (k := k) _).some]
    exact Int.natCast_nonneg _
  one_nonneg i := by
    rw [← of_unit]
    change 0 ≤ coordinates k _ i
    rw [coordinates_count k (LocallyFinite.finite_length (k := k) _).some]
    exact Int.natCast_nonneg _

end GrothendieckRing
end CatLib
