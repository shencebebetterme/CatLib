/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankTwoUniqueness
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Symmetry
public import CatLib.TensorCategory.Module.MatrixAlgebraConverse

/-! # Parabolic and regular uniqueness in Proposition 6.2

The internal end of a minimum simple in rank twelve has carrier
`𝟙 ⊞ Y₁₃`. Label 5 is `Y₁₃`, the product of the two endpoint generators.
Its square contains the unit and itself once each, so the uniqueness
argument of §7.1 applies. In rank twenty-four the carrier is the unit,
and the module is regular.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits MonObj Actions
open scoped goldenRatio

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The full square of the product of the commuting generators, computed
from right multiplication by the generators. -/
theorem endpoint_square {T : FusionTable 24} {d : Fin 24 → Fin 24}
    (laws : T.Laws 0 d) (rule : ∀ v c j, T v (generator c) j = rank24.N c v j) (j : Fin 24) :
    T 5 5 j = if j ∈ ({0, 1, 3, 5} : Finset (Fin 24)) then 1 else 0 := by
  have step : ∀ i, rank24.N s₃ (generator s₁) i = if i = 5 then 1 else 0 := by decide +kernel
  have h := laws.assoc 5 (generator s₁) (generator s₃) j
  simp only [rule, step, ite_mul, _root_.one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [← h]
  clear h
  revert j
  decide +kernel

universe v
variable {C M N : Type*} [Category.{v} C] [FusionCategory ℂ C]
    [Category.{v} M] [Abelian M] [MonoidalLeftAction C M]
    [Category.{v} N] [Abelian N] [MonoidalLeftAction C N]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)
    (sm : ∀ x : M, IsFiniteSemisimple x) (sn : ∀ y : N, IsFiniteSemisimple y)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))
    {H : M → C} {K : N → C}

include unit fusion in
/-- Dimension and the two channels entering the associativity calculation. -/
theorem endpoint_channels :
    1 < fusionFPDim ℂ (e 5).rep ∧
    Module.finrank ℂ ((e 5).rep ⊗ (e 5).rep ⟶ 𝟙_ C) = 1 ∧
    Module.finrank ℂ ((e 5).rep ⊗ (e 5).rep ⟶ (e 5).rep) = 1 := by
  let := SimpleClass.fintype ℂ C
  have laws := categoryTable_laws ℂ e
  rw [← unit, Equiv.symm_apply_apply] at laws
  have h := endpoint_square laws fusion
  let u : (e 0).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  refine ⟨?_, ?_, ?_⟩
  · rw [hecke_dimensions ℂ e unit fusion, show (word 5).length = 2 from rfl,
      Real.goldenRatio_sq]
    linarith [Real.goldenRatio_pos]
  · rw [← (Linear.homCongr ℂ (Iso.refl ((e 5).rep ⊗ (e 5).rep)) u).finrank_eq,
      ← simple_hom_finrank_swap ℂ (e 0).rep]
    exact (h 0).trans (by decide)
  · rw [← simple_hom_finrank_swap ℂ (e 5).rep]
    exact (h 5).trans (by decide)

include unit fusion sm sn im inn in
/-- Uniqueness of the parabolic module from its minimum internal end. -/
theorem rank12_unique (m : SimpleClass M) (n : SimpleClass N)
    (hm : ∀ x, ModuleInternalHom C m.rep x (H x))
    (hn : ∀ y, ModuleInternalHom C n.rep y (K y))
    (a : H m.rep ≅ (𝟙_ C) ⊞ (e 5).rep) (b : K n.rep ≅ (𝟙_ C) ⊞ (e 5).rep) :
    Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨dim, p, q⟩ := endpoint_channels e unit fusion
  exact theorem7_1_profileII dim p q sm sn im inn m n hm hn a b

/-- Every algebra carried by a copy of the tensor unit is trivial. -/
theorem trivial_algebra_of_carrier (A : Mon C) (a : A.X ≅ 𝟙_ C) :
    Nonempty (Mon.trivial C ≅ A) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let : Simple A.X := Simple.of_iso a
  have nz : η[A.X] ≠ 0 := by
    intro z
    apply id_nonzero A.X
    rw [← (λ_ A.X).inv_hom_id, ← MonObj.one_mul, z]
    simp
  let : IsIso η[A.X] := isIso_of_hom_simple nz
  let f := (default : Mon.trivial C ⟶ A)
  exact ⟨Mon.mkIso (asIso η[A.X]) (IsMonHom.one_hom f.hom) (IsMonHom.mul_hom f.hom)⟩

include sm im in
/-- A simple with internal end isomorphic as an object to the tensor unit
identifies the entire module category with the regular module. -/
theorem rank24_regular (m : SimpleClass M)
    (hm : ∀ x, ModuleInternalHom C m.rep x (H x)) (a : H m.rep ≅ 𝟙_ C) :
    Nonempty (ModuleEquivalence C M C) := by
  obtain ⟨u⟩ := trivial_algebra_of_carrier (endAlgebra (hm m.rep)) a
  exact ⟨((reconstructionFromSimple sm im m hm).trans
    (TwoCategory.rightModulesEquivalence u.symm)).trans (unitModuleEquivalence C)⟩

include sm sn im inn in
/-- Uniqueness in rank twenty-four from the minimum internal ends. -/
theorem rank24_unique (m : SimpleClass M) (n : SimpleClass N)
    (hm : ∀ x, ModuleInternalHom C m.rep x (H x))
    (hn : ∀ y, ModuleInternalHom C n.rep y (K y))
    (a : H m.rep ≅ 𝟙_ C) (b : K n.rep ≅ 𝟙_ C) :
    Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨f⟩ := rank24_regular sm im m hm a
  obtain ⟨g⟩ := rank24_regular sn inn n hn b
  exact ⟨f.trans g.inverse⟩

end CatLib.MoritaClassification
