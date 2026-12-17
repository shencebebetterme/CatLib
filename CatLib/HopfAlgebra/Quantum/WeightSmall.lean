/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:44:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightModule
public import Mathlib.CategoryTheory.EssentiallySmall

/-! # Essential smallness of the integral weight category

A finite basis encodes both the algebra action and every weight
projector using a small family of endomorphisms. Agreement of the
data gives a weight-preserving isomorphism, so the skeleton is small.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory Module
set_option backward.isDefEq.respectTransparency false
universe u
variable {k ι : Type u} [Field k] (D : Datum k ι)

private abbrev Coordinates :=
  Σ n : ℕ, (Specialized D → Module.End k (Fin n → k)) ×
    ((ι → ℤ) → Module.End k (Fin n → k))

private def Presents (X : WeightModule D) (c : Coordinates D) : Prop :=
  ∃ e : X.obj.V ≃ₗ[k] (Fin c.1 → k),
    (∀ r x, e (X.obj.ρ r x) = c.2.1 r (e x)) ∧
    (∀ a x, e (X.p.proj a x) = c.2.2 a (e x))

private theorem exists_coordinates (X : WeightModule D) : ∃ c, Presents D X c := by
  let e := (finBasis k X.obj.V).equivFun
  refine ⟨⟨finrank k X.obj.V, (fun r => e.conj (X.obj.ρ r)), fun a => e.conj (X.p.proj a)⟩,
    e, ?_, ?_⟩
  · intro r x
    exact (congrArg (fun y => e (X.obj.ρ r y)) (e.symm_apply_apply x)).symm
  · intro a x
    exact (congrArg (fun y => e (X.p.proj a y)) (e.symm_apply_apply x)).symm

private theorem iso_of_coordinates {X Y : WeightModule D} {c : Coordinates D}
    (hx : Presents D X c) (hy : Presents D Y c) : Nonempty (X ≅ Y) := by
  obtain ⟨e,he,he'⟩ := hx
  obtain ⟨f,hf,hf'⟩ := hy
  let i : X.obj ≅ Y.obj := FiniteModuleRep.isoMk (e.trans f.symm).toModuleIso (by
    intro r x
    apply f.injective
    change f (f.symm (e (X.obj.ρ r x))) = f (Y.obj.ρ r (f.symm (e x)))
    rw [f.apply_symm_apply, he, hf, f.apply_symm_apply])
  refine ⟨isoMk i (fun a => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))⟩
  apply f.injective
  change f (Y.p.proj a (f.symm (e x))) = f (f.symm (e (X.p.proj a x)))
  rw [hf', f.apply_symm_apply, f.apply_symm_apply, he']

instance essentiallySmall : EssentiallySmall.{u} (WeightModule D) := by
  apply (essentiallySmall_iff _).mpr
  refine ⟨?_, inferInstance⟩
  let X := (fromSkeleton (WeightModule D)).obj
  apply small_of_injective (f := fun i => (exists_coordinates D (X i)).choose)
  intro i j e
  dsimp only at e
  have h := (exists_coordinates D (X i)).choose_spec
  rw [e] at h
  rw [← toSkeleton_fromSkeleton_obj i, ← toSkeleton_fromSkeleton_obj j,
    toSkeleton_eq_toSkeleton_iff]
  exact iso_of_coordinates D h (exists_coordinates D (X j)).choose_spec

end CatLib.QuantumGroup.Lusztig.WeightModule
