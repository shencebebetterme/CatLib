/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:42:07 +08:00
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.RingTheory.SimpleModule.Basic

/-! # Simplicity in the category of finitely generated modules

The cyclic submodule Rv is always finitely generated. Testing against these
subobjects suffices, even over rings where general submodules need more generators.
-/

@[expose] public section
namespace FGModuleCat
open CategoryTheory
universe u
variable {R : Type u} [Ring R] {M N : FGModuleCat.{u} R}

/-- A monomorphism of finite modules is injective, by testing maps R → M. -/
theorem injective_of_mono (f : M ⟶ N) [Mono f] : Function.Injective f.hom.hom := by
  intro v w e
  let ι (m : M) : of R R ⟶ M := ofHom (LinearMap.toSpanSingleton R M m)
  have h : ι v ≫ f = ι w ≫ f := by
    apply hom_ext
    apply LinearMap.ext
    intro r
    change f.hom.hom (r • v) = f.hom.hom (r • w)
    rw [map_smul,map_smul,e]
  have eq := congrArg (fun g : of R R ⟶ M => g.hom.hom 1) ((cancel_mono f).mp h)
  change (1 : R) • v = (1 : R) • w at eq
  simpa using eq

/-- A finitely generated module is a categorical simple object iff every
nonzero v generates the whole module, equivalently it is a simple R-module. -/
theorem simple_iff_isSimpleModule (M : FGModuleCat.{u} R) : Simple M ↔ IsSimpleModule R M := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  constructor
  · intro h
    have nt : Nontrivial M := by
      apply not_subsingleton_iff_nontrivial.mp
      intro s
      exact (Simple.mono_isIso_iff_nonzero (𝟙 M)).mp inferInstance
        (hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _))
    refine ⟨nt, fun v hv => ?_⟩
    let t := LinearMap.toSpanSingleton R M v
    let S := LinearMap.range t
    let : Module.Finite R S := Module.Finite.of_surjective t.rangeRestrict
      (by rintro ⟨_,r,rfl⟩; exact ⟨r,rfl⟩)
    let i : of R S ⟶ M := ofHom S.subtype
    have : Mono i := ⟨fun f g e => hom_ext (LinearMap.ext fun x =>
      Subtype.ext (congrArg (fun m => m.hom.hom x) e))⟩
    have ne : i ≠ 0 := by
      intro e
      have eq := congrArg (fun f : of R S ⟶ M => f.hom.hom (t.rangeRestrict 1)) e
      change (1 : R) • v = 0 at eq
      exact hv (by simpa using eq)
    have := isIso_of_mono_of_nonzero ne
    intro w
    obtain ⟨u, hu⟩ := (isoToLinearEquiv (asIso i)).surjective w
    exact hu ▸ u.property
  · rintro ⟨nt, cyclic⟩
    refine ⟨fun {N} f _ => ⟨?_, ?_⟩⟩
    · intro iso zero
      obtain ⟨v,hv⟩ := exists_ne (0 : M)
      obtain ⟨u,hu⟩ := (isoToLinearEquiv (asIso f)).surjective v
      change f.hom.hom u = v at hu
      rw [zero] at hu
      exact hv hu.symm
    · intro ne
      obtain ⟨v,hv⟩ : ∃ v, f.hom.hom v ≠ 0 := by
        by_contra! eq
        exact ne (hom_ext (LinearMap.ext eq))
      have surj : Function.Surjective f.hom.hom := by
        intro w
        obtain ⟨r,hr⟩ := cyclic _ hv w
        exact ⟨r • v, (map_smul f.hom.hom r v).trans hr⟩
      let e := LinearEquiv.ofBijective f.hom.hom ⟨injective_of_mono f, surj⟩
      exact (show IsIso e.toFGModuleCatIso.hom from inferInstance)

end FGModuleCat
