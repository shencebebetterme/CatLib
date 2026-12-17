/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:56:46 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SchurGenerators
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Algebra.Module.Torsion.Field

/-! # Full faithfulness of idempotent endofunctors on Schur generators

Let `H` be generated additively by pairwise orthogonal Schur objects.
A linear functor that kills none of the generators is faithful. For an
endofunctor `F` with `F² X ≅ F X`, the spaces of maps between objects
in its image have unchanged finite dimension, hence `F` is full there.
Fullness passes to retracts and then to all objects by the finite
resolutions of their identities. No natural choice of `F² X ≅ F X`,
additive completion or abelian structure on `H` is required.

See EGNO, *Tensor Categories*, §1.5 for the matrix description of
morphisms in split semisimple categories.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace CatLib.SchurGenerators
set_option backward.isDefEq.respectTransparency false

variable {k I H : Type*} [Field k] [Category* H] [Preadditive H] [Linear k H]
    (d : SchurGenerators k I H)

/-- Matrix coefficients obtained by postcomposition with maps to
generators detect equality of morphisms. -/
theorem hom_ext_to {X Y : H} {f g : X ⟶ Y}
    (h : ∀ (i : I) (a : Y ⟶ d.obj i), f ≫ a = g ≫ a) : f = g := by
  obtain ⟨n,a,p,q,e⟩ := d.generate Y
  rw [← Category.comp_id f, ← Category.comp_id g, ← e, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [← Category.assoc, ← Category.assoc, h (a t)]

include d in
/-- All Hom spaces are finite dimensional, even if the indexing set is infinite. -/
theorem hom_finite_all (X Y : H) : Module.Finite k (X ⟶ Y) := by
  obtain ⟨n,a,p,q,e⟩ := d.generate X
  let F : (X ⟶ Y) →ₗ[k] (∀ t, d.obj (a t) ⟶ Y) :=
    LinearMap.pi fun t => Linear.leftComp k Y (q t)
  let (t : Fin n) := d.hom_finite (a t) Y
  apply FiniteDimensional.of_injective F
  intro f g h
  rw [← Category.id_comp f, ← Category.id_comp g, ← e, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Category.assoc, Category.assoc]
  exact congrArg (p t ≫ ·) (congrFun h t)

/-- A Schur generator has nonzero identity, since its endomorphism algebra is `k`. -/
theorem generator_id_ne_zero (i : I) : 𝟙 (d.obj i) ≠ 0 := by
  intro h
  apply one_ne_zero (α := k)
  apply (d.endEquiv i).injective
  rw [map_zero]
  change (1 : k) • 𝟙 (d.obj i) = 0
  rw [one_smul, h]

section
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    (F : H ⥤ C) [F.Linear k]

/-- On a pair of distinct generators there are only zero maps, and on a
single generator the scalar action on a nonzero identity is faithful. -/
theorem map_injective_pair (nz : ∀ i, 𝟙 (F.obj (d.obj i)) ≠ 0) (i j : I) :
    Function.Injective (F.map : (d.obj i ⟶ d.obj j) → _) := by
  intro f g h
  by_cases e : i = j
  · subst j
    obtain ⟨a,rfl⟩ := (d.endEquiv i).surjective f
    obtain ⟨b,rfl⟩ := (d.endEquiv i).surjective g
    change F.map (a • 𝟙 (d.obj i)) = F.map (b • 𝟙 (d.obj i)) at h
    rw [F.map_smul, F.map_smul, F.map_id] at h
    exact congrArg (d.endEquiv i) (smul_left_injective k (nz i) h)
  · exact (d.orthogonal e f).trans (d.orthogonal e g).symm

/-- A linear functor that preserves nonvanishing on the generators is faithful. -/
theorem faithful_of_nonzero_generators (nz : ∀ i, 𝟙 (F.obj (d.obj i)) ≠ 0) : F.Faithful := by
  constructor
  intro X Y f g h
  apply d.hom_ext
  intro i p
  apply d.hom_ext_to
  intro j q
  apply d.map_injective_pair F nz i j
  simp only [F.map_comp, h]

include d in
/-- In particular it suffices for `F` to preserve all nonzero objects. -/
theorem faithful_of_nonzero (nz : ∀ X, 𝟙 X ≠ 0 → 𝟙 (F.obj X) ≠ 0) : F.Faithful :=
  d.faithful_of_nonzero_generators F fun i => nz _ (d.generator_id_ne_zero i)

end

section
variable {C : Type*} [Category* C] [Preadditive C] (F : H ⥤ C) [F.Additive]

/-- An additive functor is full as soon as maps between images of all
pairs of generators lift. Expand the target and then the source identity. -/
theorem full_of_generators
    (h : ∀ i j, Function.Surjective (F.map : (d.obj i ⟶ d.obj j) → _)) : F.Full := by
  have lift (i : I) (Y : H) (f : F.obj (d.obj i) ⟶ F.obj Y) :
      ∃ g : d.obj i ⟶ Y, F.map g = f := by
    obtain ⟨n,a,p,q,e⟩ := d.generate Y
    choose b hb using fun t => h i (a t) (f ≫ F.map (p t))
    have ey := congrArg F.map e
    simp only [F.map_sum, F.map_comp, F.map_id] at ey
    refine ⟨∑ t, b t ≫ q t, ?_⟩
    simp only [F.map_sum, F.map_comp, hb, Category.assoc, ← Preadditive.comp_sum, ey,
      Category.comp_id]
  constructor
  intro X Y f
  obtain ⟨n,a,p,q,e⟩ := d.generate X
  choose b hb using fun t => lift (a t) Y (F.map (q t) ≫ f)
  have ex := congrArg F.map e
  simp only [F.map_sum, F.map_comp, F.map_id] at ex
  refine ⟨∑ t, p t ≫ b t, ?_⟩
  simp only [F.map_sum, F.map_comp, hb, ← Category.assoc, ← Preadditive.sum_comp, ex,
    Category.id_comp]

end

/-- Surjectivity on morphisms passes to a pair of retracts by extending
a morphism along the retractions, lifting, then restricting back. -/
theorem map_surjective_retract {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {X Y X' Y' : A} (p : Retract X X') (q : Retract Y Y')
    (h : Function.Surjective (F.map : (X' ⟶ Y') → _)) :
    Function.Surjective (F.map : (X ⟶ Y) → _) := by
  intro f
  obtain ⟨b,hb⟩ := h (F.map p.r ≫ f ≫ F.map q.i)
  refine ⟨p.i ≫ b ≫ q.r, ?_⟩
  rw [F.map_comp, F.map_comp, hb]
  change (p.map F).i ≫ ((p.map F).r ≫ f ≫ (q.map F).i) ≫ (q.map F).r = f
  rw [Category.assoc, Category.assoc, (q.map F).retract, Category.comp_id, (p.map F).retract_assoc]

variable (F : H ⥤ H) [F.Additive] [F.Linear k]

include d in
/-- An objectwise idempotent faithful endofunctor induces bijections
on the Hom spaces between objects in its image. -/
theorem map_bijective_on_image [F.Faithful]
    (idempotent : ∀ X, Nonempty (F.obj (F.obj X) ≅ F.obj X)) (X Y : H) :
    Function.Bijective (F.map : (F.obj X ⟶ F.obj Y) → _) := by
  obtain ⟨i⟩ := idempotent X
  obtain ⟨j⟩ := idempotent Y
  let := d.hom_finite_all (F.obj X) (F.obj Y)
  let := d.hom_finite_all (F.obj (F.obj X)) (F.obj (F.obj Y))
  have eq := (Linear.homCongr k i.symm j.symm).finrank_eq
  exact ⟨F.map_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F.mapLinearMap k) eq).mp F.map_injective⟩

/-- A linear endofunctor is fully faithful when it preserves nonzero
objects, satisfies `F² X ≅ F X`, and its image contains every Schur
generator as a retract. The isomorphisms need not be natural. -/
def fullyFaithful_of_idempotent
    (nz : ∀ X, 𝟙 X ≠ 0 → 𝟙 (F.obj X) ≠ 0)
    (idempotent : ∀ X, Nonempty (F.obj (F.obj X) ≅ F.obj X))
    (dense : ∀ i, ∃ Y, Nonempty (Retract (d.obj i) (F.obj Y))) : F.FullyFaithful := by
  letI := d.faithful_of_nonzero F nz
  letI : F.Full := d.full_of_generators F fun i j => by
    obtain ⟨X,⟨p⟩⟩ := dense i
    obtain ⟨Y,⟨q⟩⟩ := dense j
    exact map_surjective_retract F p q (d.map_bijective_on_image F idempotent X Y).surjective
  exact .ofFullyFaithful F

end CatLib.SchurGenerators
