/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:43:01 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Multiplicity
public import CatLib.CategoryTheory.Semisimple.SimpleQuotients
public import CatLib.TensorCategory.Module.ActionDualAdjunction

/-! # Simple supports and indecomposable module actions

Stability under summands of `X ⊙ₗ m` detects indecomposability. A right
dual of `X` lets us reverse a nonzero map between simple classes, so in a
rigid category a single simple generator suffices. See EGNO, §7.6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C M : Type*} [Category* C] [Category* M] [MonoidalCategory C] [Abelian M]
  [MonoidalLeftAction C M] (S : Set (SimpleClass M))

/-- A set of simple classes is stable if every simple summand of `X ⊙ₗ s`
belongs to it whenever `s` does. -/
def IsStableSimpleSupport : Prop :=
  ∀ i ∈ S, ∀ (X : C) (n : ℕ) (v : Fin n → SimpleClass M),
    Nonempty (X ⊙ₗ i.rep ≅ ⨁ fun j => (v j).rep) → ∀ j, v j ∈ S

variable (ss : ∀ m : M, IsFiniteSemisimple m)

namespace IsStableSimpleSupport
variable {S} (h : IsStableSimpleSupport (C := C) S)
include h ss

/-- A nonzero `t → X ⊙ₗ s` detects membership of `t` in every stable
set containing `s`. -/
theorem of_nonzero {i j : SimpleClass M} (hi : i ∈ S) (X : C) (f : j.rep ⟶ X ⊙ₗ i.rep)
    (nz : f ≠ 0) : j ∈ S := by
  obtain ⟨n, v, ⟨e⟩⟩ := (ss (X ⊙ₗ i.rep)).exists_rep_decomposition
  by_contra hj
  apply nz
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro t
  rw [zero_comp, zero_comp]
  by_contra ne
  let := isIso_of_hom_simple ne
  have eq : j = v t := by
    simpa using SimpleClass.of_eq_iff.mpr ⟨asIso ((f ≫ e.hom) ≫ biproduct.π _ t)⟩
  exact hj (eq ▸ h i hi X n v ⟨e⟩ t)

variable [RightRigidCategory C] [∀ X : C, (actionLeft M X).Additive]

/-- Rigidity identifies the support on both ends of a nonzero
`t → X ⊙ₗ s`, via its mate `Xᘁ ⊙ₗ t → s`. -/
theorem mem_iff_of_nonzero {i j : SimpleClass M} (X : C) (f : j.rep ⟶ X ⊙ₗ i.rep)
    (nz : f ≠ 0) : i ∈ S ↔ j ∈ S := by
  refine ⟨fun hi => h.of_nonzero ss hi X f nz, fun hj => ?_⟩
  let a := actionDualAdjunction M X (Xᘁ)
  let g := (a.homEquiv j.rep i.rep).symm f
  have ng : g ≠ 0 := by
    intro z
    apply nz
    rw [← (a.homEquiv j.rep i.rep).apply_symm_apply f]
    change a.homEquiv j.rep i.rep g = _
    rw [z, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  let := epi_of_nonzero_to_simple ng
  let := (ss ((Xᘁ : C) ⊙ₗ j.rep)).isSplitEpi g
  exact h.of_nonzero ss hj (Xᘁ) (section_ g) (fun z => id_nonzero i.rep
    ((IsSplitEpi.id g).symm.trans (by rw [z, zero_comp])))

end IsStableSimpleSupport

/-- In a finite semisimple module category, indecomposability means that any
nonempty set of simples closed under simple summands of the action is all simples.
The complement of a stable set is stable by rigidity. -/
def IsIndecomposableSemisimpleAction : Prop :=
  ∀ S : Set (SimpleClass M), S.Nonempty → IsStableSimpleSupport (C := C) S → ∀ i, i ∈ S

/-- If each simple `j` is a quotient of some `X ⊙ₗ i` for every simple `i`,
the semisimple action has a single indecomposable component. -/
theorem indecomposable_of_simple_quotients {C M : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (reach : ∀ i j : SimpleClass M, ∃ (X : C) (f : X ⊙ₗ i.rep ⟶ j.rep), Epi f) :
    IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  intro S ⟨i, hi⟩ closed j
  obtain ⟨X, f, epi⟩ := reach i j
  let := (ss _).isSplitEpi f
  exact closed.of_nonzero ss hi X (section_ f) fun z =>
    id_nonzero j.rep ((IsSplitEpi.id f).symm.trans (by rw [z, zero_comp]))

/-- Suppose each simple t is a quotient of X ⊙ₗ m for some X, with m a
fixed simple object. Rigidity then forces every nonempty stable set of
simple classes to contain m and hence all simple classes. -/
theorem IsIndecomposableSemisimpleAction.of_simple_generator
    {C M : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M]
    [∀ X : C, (actionLeft M X).Additive] (ss : ∀ n : M, IsFiniteSemisimple n)
    (m : M) [Simple m]
    (gen : ∀ j : SimpleClass M, ∃ (X : C) (p : X ⊙ₗ m ⟶ j.rep), Epi p) :
    IsIndecomposableSemisimpleAction (C := C) (M := M) := by
  intro S nonempty stable
  have mem (j : SimpleClass M) : SimpleClass.of m ∈ S ↔ j ∈ S := by
    obtain ⟨X, p, epi⟩ := gen j
    let e := (actionLeft M X).mapIso (SimpleClass.repOfIso m)
    let q := e.hom ≫ p
    let := (ss _).isSplitEpi q
    exact stable.mem_iff_of_nonzero ss X (section_ q) fun z =>
      id_nonzero j.rep ((IsSplitEpi.id q).symm.trans (by rw [z, zero_comp]))
  obtain ⟨i, hi⟩ := nonempty
  exact fun j => (mem j).mp ((mem i).mpr hi)

end CatLib
