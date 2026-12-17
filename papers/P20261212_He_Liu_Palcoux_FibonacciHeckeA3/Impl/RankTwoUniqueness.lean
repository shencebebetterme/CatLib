/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.FusionCategory.TwoSummandAlgebra
public import CatLib.FusionCategory.SimpleModuleGenerator
public import CatLib.FusionCategory.Witt.InternalEndSeparability
public import CatLib.TwoCategory.ChangeAlgebra
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # The profile II uniqueness step in Theorem 7.1

The two minimum simples in profile II have internal ends with underlying
objects `𝟙 ⊞ X₁` and `𝟙 ⊞ X₂`. It suffices to use the first. The
nonvanishing condition on the unit channel follows from separability.
After an algebra isomorphism has been constructed, reconstruction and
change of scalars give an equivalence respecting the full action.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Limits

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

universe v
variable {C M N : Type*} [Category.{v} C] [FusionCategory ℂ C]
    [Category.{v} M] [Abelian M] [MonoidalLeftAction C M]
    [Category.{v} N] [Abelian N] [MonoidalLeftAction C N]
    {X : C} [Simple X] (dim : 1 < fusionFPDim ℂ X)
    (pdim : Module.finrank ℂ (X ⊗ X ⟶ 𝟙_ C) = 1)
    (qdim : Module.finrank ℂ (X ⊗ X ⟶ X) = 1)
    (sm : ∀ x : M, IsFiniteSemisimple x) (sn : ∀ y : N, IsFiniteSemisimple y)
    {H : M → C} {K : N → C}

include dim pdim qdim sm sn in
/-- The two internal ends are isomorphic as unital associative algebras. -/
theorem theorem7_1_internal_end {m : M} {n : N}
    (hm : ∀ x, ModuleInternalHom C m x (H x)) (hn : ∀ y, ModuleInternalHom C n y (K y))
    (a : H m ≅ (𝟙_ C) ⊞ X) (b : K n ≅ (𝟙_ C) ⊞ X) :
    Nonempty (endAlgebra (hm m) ≅ endAlgebra (hn n)) :=
  TwoSummandAlgebra.Splitting.nonempty_iso_of_separable ℂ
    (A := endAlgebra (hm m)) (B := endAlgebra (hn n)) dim pdim qdim a b
    (separable_endAlgebra ℂ hm sm) (separable_endAlgebra ℂ hn sn)

include dim pdim qdim sm sn in
/-- Indecomposable semisimple modules with such a simple have the same
module equivalence class. -/
theorem theorem7_1_profileII
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))
    (m : SimpleClass M) (n : SimpleClass N)
    (hm : ∀ x, ModuleInternalHom C m.rep x (H x))
    (hn : ∀ y, ModuleInternalHom C n.rep y (K y))
    (a : H m.rep ≅ (𝟙_ C) ⊞ X) (b : K n.rep ≅ (𝟙_ C) ⊞ X) :
    Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨e⟩ := theorem7_1_internal_end dim pdim qdim sm sn hm hn a b
  exact ⟨((reconstructionFromSimple sm im m hm).trans
    (TwoCategory.rightModulesEquivalence e)).trans (reconstructionFromSimple sn inn n hn).inverse⟩

open scoped MonoidalLeftAction Classical
local instance : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ

variable [Linear ℂ M] [LinearModuleCategory C M ℂ]
    [Linear ℂ N] [LinearModuleCategory C N ℂ]

/-- A diagonal of the action matrices with a one at the unit and at `X`,
and zeros elsewhere. -/
def ProfileIIDiagonal (X : C) [Simple X] (m : SimpleClass M) : Prop :=
  ∀ i : SimpleClass C, moduleActionMatrix ℂ i.rep m m =
    (if i = SimpleClass.of (𝟙_ C) then 1 else 0) + (if i = SimpleClass.of X then 1 else 0)

include sm in
theorem carrierOfDiagonal (m : SimpleClass M)
    (hm : ∀ x, ModuleInternalHom C m.rep x (H x)) (diag : ProfileIIDiagonal X m) :
    Nonempty (H m.rep ≅ (𝟙_ C) ⊞ X) := by
  let I := (𝟙_ C) ⊞ X
  let s := IsMultifusionCategory.semisimple (k := ℂ) (C := C)
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let r (i : SimpleClass C) := Module.finrank ℂ (i.rep ⊙ₗ m.rep ⟶ m.rep)
  let h := fusionWitnessOfSplit ℂ (split_of_isAlgClosed C ℂ) m.rep m.rep
  refine ⟨(hm m.rep).uniqueUpToIso h ≪≫ ((s I).isoSimpleBiproduct ℂ r ?_).symm⟩
  intro i
  let E : (i.rep ⟶ I) ≃ₗ[ℂ] (i.rep ⟶ 𝟙_ C) × (i.rep ⟶ X) :=
    { toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
      invFun a := biprod.lift a.1 a.2
      left_inv f := by apply biprod.hom_ext <;> simp
      right_inv a := by simp
      map_add' f g := by simp
      map_smul' c f := by simp }
  rw [E.finrank_eq, Module.finrank_prod, simpleClass_hom_finrank, ite_eq_left rfl, mul_one,
    finrank_hom_simple_simple ℂ, finrank_hom_simple_simple ℂ,
    ← SimpleClass.of_eq_iff, ← SimpleClass.of_eq_iff, SimpleClass.of_rep]
  dsimp only [r]
  rw [← (sm _).finrank_simple_swap ℂ m]
  have d := diag i
  unfold moduleActionMatrix at d
  exact_mod_cast d.symm

include dim pdim qdim sm sn in
/-- Profile II uniqueness directly from one diagonal in each module.
The internal Homs, algebra structures and equivalence are constructed. -/
theorem theorem7_1_of_diagonals
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))
    (m : SimpleClass M) (n : SimpleClass N)
    (dm : ProfileIIDiagonal X m) (dn : ProfileIIDiagonal X n) :
    Nonempty (ModuleEquivalence C M N) := by
  let hm (x : M) := fusionWitness (C := C) ℂ m.rep x
  let hn (y : N) := fusionWitness (C := C) ℂ n.rep y
  obtain ⟨a⟩ := carrierOfDiagonal sm m hm dm
  obtain ⟨b⟩ := carrierOfDiagonal sn n hn dn
  exact theorem7_1_profileII dim pdim qdim sm sn im inn m n hm hn a b

end CatLib.MoritaClassification
