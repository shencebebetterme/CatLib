/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:00:05 +08:00
-/
module

public import CatLib.TensorCategory.Extension.GradedAdjoints
public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import CatLib.CategoryTheory.Semisimple.Deligne

/-! # Schur generators of an orthogonal union of categories

A presentation of each component `H_g` by a finite split semisimple
category gives a family of Schur generators indexed by `Σ g, Irr(H_g)`.
The resolution of `𝟙 X` lies wholly in the component indexed by `d X`,
so this does not require direct sums between distinct components.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedAdjoints
open CategoryTheory Limits DeligneTensorProduct
set_option backward.isDefEq.respectTransparency false

universe u

section Assembly
variable (k : Type*) [Field k] {G H : Type*} [Category* H] [Preadditive H] [Linear k H]
  (d : H → G) (orth : ∀ {X Y : H} (f : X ⟶ Y), d X ≠ d Y → f = 0)
  {I : G → Type*} (s : ∀ g, SchurGenerators k (I g) (fiber d g).FullSubcategory)

/-- Combine generating families `S_g` for pairwise orthogonal components.
Labels are pairs `⟨g,i⟩` and the associated object is `S_g(i)` in `H`. -/
def assemble : SchurGenerators k (Σ g, I g) H where
  obj i := ((s i.1).obj i.2).obj
  scalars i := (bijective_algebraMap_end_map_iff k (fiber d i.1).ι
    (fiber d i.1).fullyFaithfulι _).mpr ((s i.1).scalars i.2)
  orthogonal := by
    rintro ⟨g,i⟩ ⟨h,j⟩ ne f
    by_cases e : g = h
    · subst h
      have u := (s g).orthogonal (i := i) (j := j) (fun a => ne (congrArg (Sigma.mk g) a))
        (ObjectProperty.homMk f)
      exact (congrArg (fiber d g).ι.map u).trans ((fiber d g).ι.map_zero _ _)
    · apply orth f
      exact fun a => e ((((s g).obj i).property : d _ = g).symm.trans
        (a.trans ((s h).obj j).property))
  generate X := by
    obtain ⟨n,a,p,q,e⟩ := (s (d X)).generate ⟨X,rfl⟩
    refine ⟨n, fun t => ⟨d X, a t⟩, fun t => (p t).hom, fun t => (q t).hom, ?_⟩
    have f := congrArg (fun t => (fiber d (d X)).ι.map t) e
    simp only [Functor.map_sum, Functor.map_comp] at f
    exact f

end Assembly

section Models
variable {k : Type u} [Field k] {C : Type (u+1)} [Category.{u} C] [Preadditive C] [Linear k C]
  (c : FiniteModel.{u,u+1} k C)

/-- Enumerate the simple objects of the presenting category by
`Fin (Nat.card (SimpleClass c.A))`, lifted to the universe of `k`. -/
def FiniteModel.simpleEquiv : simpleLabels.{u} c.A ≃ SimpleClass c.A := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := c.A)
  let := Fintype.ofFinite (SimpleClass c.A)
  exact Equiv.ulift.trans (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm

/-- The images of simple representatives under `c.equiv : c.A ≌ C` generate `C`. -/
def FiniteModel.schurGenerators [IsAlgClosed k] : SchurGenerators k (simpleLabels.{u} c.A) C :=
  SchurGenerators.ofFullyFaithful k c.equiv.inverse c.equiv.fullyFaithfulInverse
    (fun i => c.equiv.functor.obj (c.simpleEquiv i).rep) c.simpleEquiv
    (fun i => (c.equiv.unitIso.app (c.simpleEquiv i).rep).symm)
    (split_of_isAlgClosed c.A k) c.ss

end Models

variable {k G : Type u} [Field k] {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
  {d : H → G} (models : ∀ g, FiniteModel.{u,u+1} k (fiber d g).FullSubcategory)

/-- A homogeneous label specifies a component `g` and a simple object of its model. -/
abbrev Labels := Σ g, simpleLabels.{u} (models g).A

instance [Finite G] : Finite (Labels models) :=
  inferInstanceAs (Finite (Σ g, simpleLabels.{u} (models g).A))

variable (k) [IsAlgClosed k] (d) (orth : ∀ {X Y : H} (f : X ⟶ Y), d X ≠ d Y → f = 0)

/-- The family `Σ g, Irr(H_g)` gives Schur generators of `H` over an algebraically closed field. -/
def schurGenerators (models : ∀ g, FiniteModel.{u,u+1} k (fiber d g).FullSubcategory) :
    SchurGenerators k (Labels models) H :=
  assemble k d orth fun g => (models g).schurGenerators

/-- The generator labelled by `⟨g,i⟩` has degree `g`. -/
theorem schurGenerators_degree
    (models : ∀ g, FiniteModel.{u,u+1} k (fiber d g).FullSubcategory) (i : Labels models) :
    d ((schurGenerators k d orth models).obj i) = i.1 :=
  ((models i.1).schurGenerators.obj i.2).property

/-- A nonzero object in each component guarantees a Schur generator in every degree. -/
theorem schurGenerators_surjective
    (models : ∀ g, FiniteModel.{u,u+1} k (fiber d g).FullSubcategory)
    (support : ∀ g, ∃ X : H, d X = g ∧ ¬ IsZero X) :
    Function.Surjective (fun i => d ((schurGenerators k d orth models).obj i)) := by
  intro g
  obtain ⟨X,rfl,nz⟩ := support g
  by_contra h
  apply nz
  apply (IsZero.iff_id_eq_zero X).mpr
  apply (schurGenerators k d orth models).hom_ext
  intro i f
  rw [orth f (fun e => h ⟨i,e⟩), zero_comp, zero_comp]

end CatLib.GradedAdjoints
