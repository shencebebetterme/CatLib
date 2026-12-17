/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws
public import CatLib.FusionRing.PositiveBasis
public import Mathlib.RingTheory.FreeRing
public import Mathlib.Algebra.RingQuot

/-! # Classes of objects, tensor products and fusion matrices -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical

namespace CatLib

universe w v u

/-- EGNO 1.5.8. An integral virtual combination of simple isomorphism classes of `C`.
Finite support permits infinitely many different simple objects in the category. -/
abbrev GrothendieckGroup (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :=
  SimpleClass C →₀ ℤ

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The class contributed by the factors of a composition series `s`, with multiplicities. -/
def ObjectCompositionSeries.toGrothendieckGroup {X : C} (s : ObjectCompositionSeries X) :
    GrothendieckGroup C := (s.factors.map (fun i => Finsupp.single i (1 : ℤ))).sum

/-- A simple last quotient contributes one copy of its class. -/
@[simp] theorem ObjectCompositionSeries.class_snoc (S : ShortComplex C) (h : S.ShortExact)
    (hX : Simple S.X₃) (s : ObjectCompositionSeries S.X₁) :
    (s.snoc S h hX).toGrothendieckGroup =
      Finsupp.single (@SimpleClass.of _ _ _ S.X₃ hX) 1 + s.toGrothendieckGroup := by
  simp [toGrothendieckGroup, factors]

variable [MonoidalCategory C]

/-- Relations in the object-generator presentation of the Grothendieck ring. The exact
sequence relation uses the abelian structure and the product uses the given tensor. -/
inductive GrothendieckRelation : FreeRing C → FreeRing C → Prop where
  /-- Isomorphic objects represent the same class. -/
  | iso {X Y : C} (e : X ≅ Y) : GrothendieckRelation (.of X) (.of Y)
  /-- A short exact sequence adds its outer terms. -/
  | exactSeq (S : ShortComplex C) (h : S.ShortExact) :
      GrothendieckRelation (.of S.X₂) (.of S.X₁ + .of S.X₃)
  /-- Tensor product induces multiplication. -/
  | tensor (X Y : C) : GrothendieckRelation (.of (X ⊗ Y)) (.of X * .of Y)
  /-- The tensor unit gives the ring identity. -/
  | unit : GrothendieckRelation (.of (𝟙_ C)) 1

/-- The universal ring receiving an isomorphism-invariant, exact-additive and
tensor-multiplicative class of objects. This is the presentation of §4.5 by all objects. -/
abbrev GrothendieckRing (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] :=
  RingQuot (GrothendieckRelation (C := C))

namespace GrothendieckRing

/-- Send the object `X` to its generator in the Grothendieck ring. -/
def of (X : C) : GrothendieckRing C := RingQuot.mkRingHom _ (FreeRing.of X)

/-- Isomorphic objects have the same class. -/
theorem of_iso {X Y : C} (e : X ≅ Y) : of X = of Y :=
  RingQuot.mkRingHom_rel (.iso e)

/-- The class of the middle term of `S` is the sum of the classes of its ends. -/
theorem of_shortExact (S : ShortComplex C) (h : S.ShortExact) : of S.X₂ = of S.X₁ + of S.X₃ :=
  (RingQuot.mkRingHom_rel (.exactSeq S h)).trans (map_add _ _ _)

/-- Multiplication of classes of actual objects computes their ordered tensor product. -/
@[simp] theorem of_tensor (X Y : C) : of (X ⊗ Y) = of X * of Y :=
  (RingQuot.mkRingHom_rel (.tensor X Y)).trans (map_mul _ _ _)

/-- The class of the tensor unit is the ring identity. -/
@[simp] theorem of_unit : of (𝟙_ C) = 1 :=
  (RingQuot.mkRingHom_rel .unit).trans (map_one _)

/-- Additive-on-exact-sequences, multiplicative-on-tensors invariants `f` yield ring maps. -/
def lift {R : Type*} [Ring R] (f : C → R)
    (iso : ∀ {X Y : C}, (X ≅ Y) → f X = f Y)
    (add : ∀ (S : ShortComplex C), S.ShortExact → f S.X₂ = f S.X₁ + f S.X₃)
    (mul : ∀ X Y, f (X ⊗ Y) = f X * f Y) (unit : f (𝟙_ C) = 1) :
    GrothendieckRing C →+* R :=
  RingQuot.lift ⟨FreeRing.lift f, by
    intro x y h
    cases h with
    | iso e => simpa using iso e
    | exactSeq S h => simpa using add S h
    | tensor X Y => simpa using mul X Y
    | unit => simpa using unit⟩

/-- The lift agrees with the original invariant on every object. -/
@[simp] theorem lift_of {R : Type*} [Ring R] (f : C → R) (hi ha hm hu) (X : C) :
    lift f hi ha hm hu (of X) = f X := by simp [lift, of]

end GrothendieckRing

variable (k : Type w) [Field k] [Linear k C]

/-- In a split semisimple category this is the multiplicity of `Z` in `X ⊗ Y` for simple
`Z` (4.9). The Hom-space formula also makes sense before imposing those hypotheses. -/
def fusionMultiplicity (X Y Z : C) : ℕ := Module.finrank k (Z ⟶ X ⊗ Y)

/-- The multiplicities are independent of the three representatives. -/
theorem fusionMultiplicity_congr {X X' Y Y' Z Z' : C}
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') :
    fusionMultiplicity k X Y Z = fusionMultiplicity k X' Y' Z' :=
  (Linear.homCongr k c (a ⊗ᵢ b)).finrank_eq

variable [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- The fusion matrix of `X` has input simple `j` in column `j` and output simple `i`
in row `i`. The entry is the dimension of `Hom(i, X ⊗ j)`. In a split semisimple category
this counts the multiplicity of the simple `i` in `X ⊗ j`. -/
def fusionMatrix (X : C) : Matrix (SimpleClass C) (SimpleClass C) ℕ :=
  fun i j => fusionMultiplicity k X j.rep i.rep

/-- For an actual object `X` in a fusion category, its FP dimension is the spectral radius
of its complexified fusion matrix (§§3.3 and 4.5). -/
def fusionFPDim [IsAlgClosed k] (X : C) : ℝ := by
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  exact (spectralRadius ℂ ((fusionMatrix k X).map (Nat.castRingHom ℂ))).toReal

variable [IsAlgClosed k]

/-- Total FP dimension of a fusion category, summing the squared simple dimensions (6.1.8). -/
def fusionGlobalFPDim : ℝ := by
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  exact ∑ i : SimpleClass C, fusionFPDim k i.rep ^ 2

/-- Definition 9.6.1. Every object in an integral fusion category has integral FP dimension. -/
def IsIntegralFusion : Prop := ∀ X : C, ∃ n : ℤ, fusionFPDim k X = n

/-- Definition 9.6.1. Weak integrality asks only that the global FP dimension be an integer. -/
def IsWeaklyIntegralFusion : Prop := ∃ n : ℤ, fusionGlobalFPDim (C := C) k = n

/-- Integrality implies weak integrality by summing integer squares over the simple classes. -/
theorem IsIntegralFusion.isWeaklyIntegral (h : IsIntegralFusion (C := C) k) :
    IsWeaklyIntegralFusion (C := C) k := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  choose d hd using h
  refine ⟨∑ i : SimpleClass C, d i.rep ^ 2, ?_⟩
  simp [fusionGlobalFPDim, hd]

end CatLib
