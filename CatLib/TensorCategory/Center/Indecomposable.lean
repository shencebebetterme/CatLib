/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:24:52 +08:00
-/
module

public import CatLib.TensorCategory.Module.DiagonalCenterEquivalence
public import CatLib.TensorCategory.Center.Finite
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # The center of an indecomposable finite multitensor category

The diagonal of any simple summand of the tensor unit is a tensor category.
The column equivalence of centers therefore gives simplicity of the central
unit, without a semisimplicity or characteristic assumption.

See Kong–Zheng, *The center functor is fully faithful*, §3 (quantum-topology
R964). The unit summand argument generalizes Ce Shen's proof in
`FusionCategory.Pointed.RestrictedDual`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits BlockMorita
open scoped CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

/-- A nonzero unit in a finite multitensor category has a simple summand. -/
theorem exists_simple_unit_retract (k : Type*) [Field k] {B : Type*} [Category* B]
    [FiniteMultitensorCategory k B] (nonzero : ¬ IsZero (𝟙_ B)) :
    ∃ (U : B) (_ : Simple U), Nonempty (Retract U (𝟙_ B)) := by
  obtain ⟨U,s,i,mi⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono nonzero
  obtain ⟨n, V, simple, _, e⟩ := MultiringCategory.tensorUnit_decomposition (C := B) k
  have ss : IsFiniteSemisimple (𝟙_ B) := ⟨n, V, simple, e⟩
  obtain ⟨r,hr⟩ := ss.simple_map_retract
    (show i ≠ 0 from fun z => Simple.not_isZero U (IsZero.of_mono_eq_zero i z))
  exact ⟨U,s,⟨⟨i,r,hr⟩⟩⟩

/-- The center of a nonzero indecomposable finite multitensor category
over an algebraically closed field is a finite tensor category. -/
theorem CentralEnd.isTensorOfIndecomposable
    (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteMultitensorCategory k C] (hc : IsIndecomposableMultitensorCategory C)
    (nz : ∃ X : C, ¬ IsZero X) : IsTensorCategory k (Center C) := by
  obtain ⟨X, nx⟩ := nz
  have n : ¬ IsZero (𝟙_ C) :=
    fun h => nx (((tensorRight X).map_isZero h).of_iso (λ_ X).symm)
  obtain ⟨U, s, ⟨p⟩⟩ := exists_simple_unit_retract k n
  let := blockFiniteTensor k p
  let : MonoidalPreadditive (Block p p) := (blockFiniteTensor k p).monoidalPreadditive
  let := CentralEnd.finiteTensor k (Block p p)
  let := CentralEnd.finiteMultitensor k C
  let e := (diagonalCenterEquivalence k p hc).equiv
  let : Simple (𝟙_ (Center (Block p p))) := RingCategory.simpleUnit k
  let : Simple (e.functor.obj (𝟙_ (Center C))) := Simple.of_iso (Functor.Monoidal.εIso e.functor).symm
  let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let : Simple ((e.functor ⋙ e.inverse).obj (𝟙_ (Center C))) :=
    simple_obj e.inverse (e.functor.obj (𝟙_ (Center C)))
  let : Simple (𝟙_ (Center C)) := Simple.of_iso (e.unitIso.app _)
  exact { unit_scalars := split_of_isAlgClosed _ k _ }

end CatLib
