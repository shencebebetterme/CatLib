/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Recognition
/-
The set of classes of simple objects in the Grothendieck ring of a multifusion category, and the
Grothendieck ring of finite-dimensional vector spaces.
-/
public import CatLib.RingTheory.ZPlusRing.Properties
public import CatLib.TensorCategory.Grothendieck.Fusion.Properties
public import CatLib.TensorCategory.Grothendieck.PerronValues.Properties
public import CatLib.TensorCategory.LocallyFinite.Properties
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section
open CatLib
/-! # The simple classes as a distinguished basis -/

namespace CatLib
open TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

namespace GrothendieckRing

section Generic

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a locally finite linear monoidal category, a basis of the Grothendieck ring formed by
the classes of the simple objects makes it a `ℤ₊`-ring: the structure constants and the
coordinates of the unit are non-negative. -/
theorem isZPlusRing_of_range_eq [AdmitsLocallyFinite k C] {ι : Type*}
    (b : Basis ι ℤ (GrothendieckRing C)) (hb : Set.range b = simpleClasses C) :
    IsZPlusRing b := by
  have hfl := AdmitsLocallyFinite.hasFiniteLength (k := k) (C := C)
  obtain ⟨a, ha⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  refine ⟨isZPlusBasis_of_range_eq b hb hfl, fun i => ?_⟩
  rw [← of_unit]
  exact repr_mk_nonneg b hb hfl _ i

/-- A finite linear abelian monoidal category has finitely many classes of simple objects in
its Grothendieck ring. -/
theorem finite_simpleClasses [AdmitsFiniteAbelian k C] : (simpleClasses C).Finite := by
  obtain ⟨n, S, -, hS⟩ := AdmitsFiniteAbelian.simple_representatives (k := k) (C := C)
  refine (Set.finite_range fun i => (of (S i) : GrothendieckRing C)).subset ?_
  rintro _ ⟨X, hX, rfl⟩
  obtain ⟨i, ⟨e⟩⟩ := hS X hX
  exact ⟨i, (of_iso e).symm⟩

end Generic

end GrothendieckRing

section Multifusion

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A semisimple multitensor category whose Grothendieck ring has finitely many classes of
simple objects is a multifusion category. -/
theorem isMultifusion_of_finite_simpleClasses [AdmitsMultitensor k C] [HasSimpleBiproducts C]
    (h : (GrothendieckRing.simpleClasses C).Finite) : AdmitsMultifusion k C := by
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_range_eq_simpleClasses k (C := C)
  have hfin : Finite (SimpleClass C) := by
    have h1 : (Set.range b).Finite := hb ▸ h
    have := h1.to_subtype
    exact Finite.of_injective_finite_range b.injective
  exact (inferInstance : AdmitsMultitensor k C).multifusion hfin inferInstance

end Multifusion

end CatLib
