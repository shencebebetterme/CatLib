/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 14:26:11 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Product
public import CatLib.FusionCategory.Fermionic.SplitFactors
public import CatLib.FusionCategory.Fermionic.Fiber
public import CatLib.FusionCategory.Fermionic.BaseChange

/-! # Descending Witt invariants through a minimal extension

For an additive invariant vanishing on the Ising class, evaluation on any minimal
extension is well defined. The relative-product relation follows by condensing
the diagonal of one factor. A relative center extends to the ordinary center.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter Witt
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Fermionic
variable {B D : SuperWitt.Model ℂ} {X Y : Witt.Model ℂ}

/-- Change the presentation of the base without changing the extension target. -/
theorem Extends.precomp (h : Extends B X) (e : LinearBraidedEquivalence ℂ D.C B.C) :
    Extends D X := by
  obtain ⟨i, hi⟩ := h
  let j : LinearBraidedEmbedding ℂ D.C B.C :=
    { F := e.equiv.functor, ff := e.equiv.fullyFaithfulFunctor }
  exact ⟨j.trans i, (SuperWitt.isMinimalExtension_iff _).mpr (by
    rw [fusionGlobalFPDim_equivalence ℂ e.equiv]
    exact (SuperWitt.isMinimalExtension_iff i).mp hi)⟩

/-- The full Drinfeld center is a minimal extension of the relative center. -/
theorem extends_center {A : Type 1} [Category.{0} A] [FusionCategory ℂ A]
    (T : SuperWitt.Over ℂ A) : Extends T.center (Witt.center ℂ A) := by
  let := FusionCategory.center ℂ A
  let := BraidedFusionCategory.ofExisting ℂ (Center A)
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := Center A)
  let := Fintype.ofFinite (SimpleClass (Center A))
  let S := SuperWitt.Complement.sub (D := Center A) T.j
  let i : LinearBraidedEmbedding ℂ (SuperWitt.Complement.model T.j
      (isMugerNondegenerate_center ℂ (C := A))).C (Center A) :=
    { F := S.property.ι, ff := S.property.fullyFaithfulι }
  refine ⟨i, (SuperWitt.isMinimalExtension_iff (B := T.center) (U := Witt.center ℂ A) i).mpr ?_⟩
  exact T.center_fpDim.trans (globalFPDim_center_of_fusion ℂ (C := A)).symm

variable {G : Type*} [AddCommGroup G] (f : WittGroup ℂ →+ G)
    (h : f (classOf Ising.model) = 0)

include h in
/-- Independence of the minimal extension for any Ising-trivial invariant. -/
theorem Extends.map_eq (x : Extends B X) (y : Extends B Y) :
    f (classOf X) = f (classOf Y) := by
  obtain ⟨n, hn, _⟩ := (y.spectrum _).mp ⟨X, x, rfl⟩
  rw [hn, map_add, map_nsmul, h, smul_zero, add_zero]

end Fermionic

namespace SuperWitt
open Fermionic
variable {G : Type*} [AddCommGroup G] (f : WittGroup ℂ →+ G)
    (h : f (Witt.classOf Ising.model) = 0)

/-- Evaluate a Witt invariant on the extension supplied by existence. -/
def extensionValue (B : Model ℂ) : G := f (Witt.classOf (exists_extension B).choose)

include h in
theorem extensionValue_eq {B : Model ℂ} {X : Witt.Model ℂ} (x : Extends B X) :
    extensionValue f B = f (Witt.classOf X) :=
  (exists_extension B).choose_spec.map_eq f h x

include h in
theorem extensionValue_invariant : IsInvariant (extensionValue f) where
  equiv B D e := by
    obtain ⟨X, x⟩ := exists_extension D
    rw [extensionValue_eq f h (x.precomp e), extensionValue_eq f h x]
  add B D E p := by
    obtain ⟨X, x⟩ := exists_extension E
    obtain ⟨Y, y⟩ := exists_extension B
    obtain ⟨U, u, e⟩ := x.cancel_left p y
    rw [extensionValue_eq f h y, extensionValue_eq f h u, extensionValue_eq f h x, e, map_sub]
    abel
  zero A _ _ T := by
    rw [extensionValue_eq f h (extends_center T), Witt.center_zero, map_zero]

/-- Factor an additive Witt invariant through base change. -/
def descendOfIsing (h : f (Witt.classOf Ising.model) = 0) : SuperWittGroup ℂ →+ G :=
  descend _ (extensionValue_invariant f h)

@[simp] theorem descendOfIsing_extension {B : Model ℂ} {X : Witt.Model ℂ} (x : Extends B X) :
    descendOfIsing f h (classOf B) = f (Witt.classOf X) :=
  (descend_classOf _ _ B).trans (extensionValue_eq f h x)

theorem descendOfIsing_comp : (descendOfIsing f h).comp (baseChange ℂ) = f := by
  apply Witt.hom_ext
  intro X
  obtain ⟨Y, y⟩ := exists_extension X.tensorSVec
  obtain ⟨E, ferm, dim, ⟨p⟩⟩ := y.factor (D := X) LinearBraidedEquivalence.refl
  obtain ⟨n, hn⟩ := four_class dim ferm
  rw [AddMonoidHom.comp_apply, baseChange_classOf, descendOfIsing_extension f h y,
    ← p.add, hn, map_add, map_nsmul, h, smul_zero, add_zero]

/-- Universal property of the super-Witt group over the complex numbers. -/
theorem factors_iff : (∃! g : SuperWittGroup ℂ →+ G, g.comp (baseChange ℂ) = f) ↔
    f (Witt.classOf Ising.model) = 0 := by
  constructor
  · rintro ⟨g, rfl, _⟩
    rw [AddMonoidHom.comp_apply, baseChange_ising, map_zero]
  · intro hf
    refine ⟨descendOfIsing f hf, descendOfIsing_comp f hf, fun g hg => ?_⟩
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := baseChange_surjective x
    exact DFunLike.congr_fun (hg.trans (descendOfIsing_comp f hf).symm) a

end SuperWitt
end CatLib
