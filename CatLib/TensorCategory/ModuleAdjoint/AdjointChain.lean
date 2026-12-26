/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Adjunction.Additive
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.CategoryTheory.Semisimple.Exact
/-
Bimodule functors between finite semisimple bimodule categories have adjoints of all orders
(Proposition 3.4.1 of Douglas, Schommer-Pries and Snyder).
-/
public import CatLib.CategoryTheory.Abelian.Opposite
public import CatLib.TensorCategory.ModuleAdjoint.RightAction
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

@[expose] public section
open CatLib
/-! # Adjoints of bimodule functors between finite semisimple bimodule categories -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits

universe w v u

section Linear

variable {k : Type w} [Semiring k] {A B : Type*} [Category A] [Preadditive A] [Linear k A]
  [Category B] [Preadditive B] [Linear k B] {F : A ⥤ B} {G : B ⥤ A}

/-- A right adjoint of a linear functor is linear. -/
theorem linear_rightAdjoint (adj : F ⊣ G) [F.Linear k] : G.Linear k where
  map_smul f r := by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_counit, adj.homEquiv_counit, F.map_smul, Linear.smul_comp,
      adj.counit_naturality, adj.counit_naturality, Linear.comp_smul]

/-- A left adjoint of a linear functor is linear. -/
theorem linear_leftAdjoint (adj : F ⊣ G) [G.Linear k] : F.Linear k where
  map_smul f r := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit, G.map_smul, Linear.comp_smul,
      adj.unit_naturality, adj.unit_naturality, Linear.smul_comp]

end Linear

section Semisimple

variable {M N : Type u} [Category.{v} M] [Preadditive M] [Category.{v} N] [Preadditive N]

/-- A right exact linear functor from a finite linear abelian category to a finite
semisimple linear abelian category has a right adjoint that is right exact linear. -/
theorem _root_.CatLib.AdmitsFiniteAbelian.exists_rightAdjoint_of_isSemisimple {k : Type w} [Field k]
    [Linear k M] [Linear k N] [AdmitsFiniteAbelian k M] [AdmitsFiniteAbelian k N] [HasSimpleBiproducts N]
    {F : M ⥤ N} (hF : IsRightExactLinear k F) :
    ∃ G : N ⥤ M, Nonempty (F ⊣ G) ∧ IsRightExactLinear k G := by
  obtain ⟨aM, haM⟩ := AdmitsLocallyFinite.abelian (k := k) (C := M)
  obtain ⟨aN, haN⟩ := AdmitsLocallyFinite.abelian (k := k) (C := N)
  subst haM haN
  have hN : ∀ X Y : N, Module.Finite k (X ⟶ Y) := AdmitsLocallyFinite.finite_hom
  have hadj : F.IsLeftAdjoint := hF.isLeftAdjoint hN
  obtain ⟨hadd, hlin, -⟩ := hF
  let adj := Adjunction.ofIsLeftAdjoint F
  have hGadd : F.rightAdjoint.Additive := adj.right_adjoint_additive
  exact ⟨F.rightAdjoint, ⟨adj⟩, hGadd, linear_rightAdjoint adj,
    (AdmitsLocallyFinite.exact_to_abelian k F.rightAdjoint).2⟩

end Semisimple

end CatLib.TensorCategory
