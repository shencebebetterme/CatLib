/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Grothendieck.SimpleSpan
public import CatLib.TensorCategory.FDRep
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.LengthFunction
public import CatLib.TensorCategory.SimpleClassSum
public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open CatLib
section

/-! # The dimension character of a Grothendieck ring -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

section Vec

variable (k : Type w) [Field k]

/-- Isomorphic finite-dimensional vector spaces have the same dimension. -/
theorem fgModuleCat_finrank_eq_of_iso {V W : FGModuleCat.{w} k} (e : V ≅ W) :
    finrank k V = finrank k W :=
  LinearEquiv.finrank_eq ((forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).mapIso e).toLinearEquiv

/-- The dimension of a tensor product of finite-dimensional vector spaces is the product of
the dimensions. -/
theorem fgModuleCat_finrank_tensor (V W : FGModuleCat.{w} k) :
    finrank k (V ⊗ W : FGModuleCat.{w} k) = finrank k V * finrank k W :=
  Module.finrank_tensorProduct

/-- The unit object of finite-dimensional vector spaces has dimension one. -/
theorem fgModuleCat_finrank_unit : finrank k (𝟙_ (FGModuleCat.{w} k)) = 1 :=
  Module.finrank_self k

/-- The dimension, as a multiplicative map from the monoid of isomorphism classes of
finite-dimensional vector spaces to the integers. -/
noncomputable def finrankMonoidHom : Skeleton (FGModuleCat.{w} k) →* ℤ where
  toFun g := (finrank k ((fromSkeleton (FGModuleCat.{w} k)).obj g) : ℤ)
  map_one' := by
    rw [Skeleton.one_eq, fgModuleCat_finrank_eq_of_iso k (fromSkeletonToSkeletonIso _),
      fgModuleCat_finrank_unit, Nat.cast_one]
  map_mul' X Y := by
    rw [Skeleton.mul_eq, fgModuleCat_finrank_eq_of_iso k (fromSkeletonToSkeletonIso _),
      fgModuleCat_finrank_tensor, Nat.cast_mul]
    rfl

/-- The value of the dimension map on the class of a vector space. -/
theorem finrankMonoidHom_toSkeleton (V : FGModuleCat.{w} k) :
    finrankMonoidHom k (toSkeleton V) = finrank k V :=
  congrArg Nat.cast (fgModuleCat_finrank_eq_of_iso k (fromSkeletonToSkeletonIso V))

/-- The dimension homomorphism from the Grothendieck ring of finite-dimensional vector spaces
to the integers. -/
noncomputable def dimHom : GrothendieckRing (FGModuleCat.{w} k) →+* ℤ :=
  liftSkeleton (finrankMonoidHom k) fun S hS => by
    rw [finrankMonoidHom_toSkeleton, finrankMonoidHom_toSkeleton, finrankMonoidHom_toSkeleton,
      fgModuleCat_finrank_of_shortExact hS, Nat.cast_add]

/-- The dimension homomorphism sends the class of a vector space to its dimension. -/
theorem dimHom_mk (V : FGModuleCat.{w} k) : dimHom k (of V) = finrank k V := by
  rw [dimHom, liftSkeleton_of, finrankMonoidHom_toSkeleton]

end Vec

section Fibre

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
  (F : C ⥤ FGModuleCat.{w} k) [F.Monoidal] [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- The character `[X] ↦ dim F(X)` of the Grothendieck ring of a category with an exact
monoidal functor `F` to finite-dimensional vector spaces. -/
noncomputable def fibreDimHom : GrothendieckRing C →+* ℤ :=
  (dimHom k).comp (map F)

/-- The character of a fibre functor sends the class of `X` to the dimension of `F(X)`. -/
theorem fibreDimHom_mk (X : C) : fibreDimHom F (of X) = finrank k (F.obj X) := by
  rw [fibreDimHom, RingHom.comp_apply, map_of, dimHom_mk]

variable [F.Faithful]

omit [MonoidalCategory C] [F.Monoidal] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- A faithful additive functor to vector spaces sends a simple object to a space of positive
dimension. -/
theorem finrank_obj_pos_of_simple (X : C) [Simple X] : 0 < finrank k (F.obj X) := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  exact Simple.not_isZero X (isZero_of_finrank_obj_eq_zero F X h)

/-- **Frobenius–Perron dimension from a fibre functor.** Let `C` be an abelian monoidal
category in which every simple object is isomorphic to a member of a finite family `S`, and
`F` a faithful exact monoidal functor from `C` to finite-dimensional vector spaces. Then for
every object `X`, the largest non-negative real eigenvalue of left multiplication by `[X]` on
`ℝ ⊗ Gr(C)` is the dimension of `F(X)`. -/
theorem perronEigenvalue_mk_eq_finrank_obj {n : ℕ} (S : Fin n → C) (hS : ∀ i, Simple (S i))
    (hS' : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (X : C) :
    ZPlusRingB.perronEigenvalue (of X : GrothendieckRing C) = finrank k (F.obj X) := by
  have hfl : ∀ X : C, HasFiniteLength X :=
    induction_simple_extension_of_faithful_exact F HasFiniteLength.zero
      (fun i p w hi hp hX hZ => HasFiniteLength.step i p w hi hp hX hZ)
  have h := perronEigenvalue_mk_eq_of_ringHom_pos S hfl hS'
    ((Int.castRingHom ℝ).comp (fibreDimHom F)) (fun i => ?_) X
  · rw [h, RingHom.comp_apply, fibreDimHom_mk]
    simp
  · have := hS i
    rw [RingHom.comp_apply, fibreDimHom_mk]
    simpa using finrank_obj_pos_of_simple F (S i)

end Fibre

end CatLib.GrothendieckRing

end

section

/-! # Values of the largest eigenvalue of multiplication by a class -/

open scoped TensorProduct

namespace ZPlusRingB

variable {A : Type*} [Ring A]

/-- The largest non-negative real eigenvalue of left multiplication is non-negative. -/
theorem perronEigenvalue_nonneg (x : A) : 0 ≤ perronEigenvalue x :=
  Real.sSup_nonneg fun _ hr => hr.1

/-- Left multiplication by `0` has no positive eigenvalue: its largest non-negative eigenvalue
is `0`. -/
theorem perronEigenvalue_zero : perronEigenvalue (0 : A) = 0 := by
  refine le_antisymm ?_ (perronEigenvalue_nonneg 0)
  refine Real.sSup_le (fun r hr => ?_) le_rfl
  obtain ⟨v, hv⟩ := hr.2.exists_hasEigenvector
  have h1 : (LinearMap.mul ℤ A 0).baseChange ℝ = 0 := by
    rw [map_zero, LinearMap.baseChange_zero]
  have h2 : (0 : ℝ ⊗[ℤ] A) = r • v := by
    have := Module.End.mem_eigenspace_iff.mp hv.1
    rwa [h1, LinearMap.zero_apply] at this
  rcases smul_eq_zero.mp h2.symm with h3 | h3
  · exact h3.le
  · exact absurd h3 hv.2

end ZPlusRingB

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Isomorphic objects have classes with the same largest eigenvalue. -/
theorem perronEigenvalue_mk_eq_of_iso {X Y : C} (e : X ≅ Y) :
    perronEigenvalue (of X : GrothendieckRing C) = perronEigenvalue (of Y) := by
  rw [of_iso e]

/-- The class of a zero object has largest eigenvalue `0`. -/
theorem perronEigenvalue_mk_of_isZero {X : C} (h : IsZero X) :
    perronEigenvalue (of X : GrothendieckRing C) = 0 := by
  rw [of_isZero h, perronEigenvalue_zero]

end ZeroMorphisms

end CatLib.GrothendieckRing

end

section

/-! # Largest eigenvalues in the Grothendieck ring of a representation category -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe u

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- For a representation `V` of a finite group whose order is invertible in `k`, the largest
non-negative real eigenvalue of left multiplication by `[V]` on `ℝ ⊗ Gr(Rep G)` is the
dimension of `V`. -/
theorem perronEigenvalue_mk_fdRep (V : FDRep k G) :
    perronEigenvalue (of V : GrothendieckRing (FDRep k G)) = finrank k V := by
  obtain ⟨n, S, hS, hS'⟩ := fdRep_finite_simples (k := k) (G := G)
  exact perronEigenvalue_mk_eq_finrank_obj (Action.forget (FGModuleCat k) G) S hS hS' V

end CatLib.GrothendieckRing

end
