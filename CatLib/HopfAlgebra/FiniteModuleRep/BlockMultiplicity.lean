/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:42:14 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.PrincipalBlock
public import CatLib.HopfAlgebra.FiniteAntipode

/-! # Block projections are determined by the isomorphism class of their images

This proves multiplicity one without choosing primitive central idempotents
or assuming that the ground field splits the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "S" => antipode k (A := H)
local notation "J" => FiniteModuleRep.unit k H
local notation "I" => FiniteModuleRep.unit k (B)
local notation "A" => regularBimodule k H
local notation "Q" => (restrict k (l₀))
local notation "E" => augmentation k H
open Module
variable {X : FiniteModuleRep k (H ⊗[k] H)}
  (r : Retract X (regularBimodule k H))
local notation "X₀" => CategoryTheory.Functor.obj (Q) X

abbrev endMap (f : A ⟶ A) : H →ₗ[k] H := f.hom.hom

theorem end_left (f : A ⟶ A) (x : H) :
    endMap k H f x = x * endMap k H f 1 := by
  have h := f.comm (x ⊗ₜ[k] (1 : H)) (1 : H)
  rw [regularBimodule_tmul, regularBimodule_tmul, antipode_one, mul_one, mul_one, mul_one] at h
  exact h

theorem end_right (f : A ⟶ A) (x : H) :
    endMap k H f x = endMap k H f 1 * x := by
  obtain ⟨y, rfl⟩ := (finite_antipode_bijective k H).surjective x
  have h := f.comm ((1 : H) ⊗ₜ[k] y) (1 : H)
  rw [regularBimodule_tmul, regularBimodule_tmul, one_mul, one_mul, one_mul] at h
  exact h

theorem regular_comm (f g : A ⟶ A) : f ≫ g = g ≫ f := by
  refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  change H at x
  change endMap k H g (endMap k H f x) = endMap k H f (endMap k H g x)
  rw [end_left k H g (endMap k H f x), end_right k H f (endMap k H g x),
    end_right k H f x, end_left k H g x, mul_assoc]

variable {Y : FiniteModuleRep k (H ⊗[k] H)}
  (s : Retract Y (regularBimodule k H))

/-- Isomorphic summands have the same projector. In particular no
nonzero summand can occur with multiplicity greater than one. -/
theorem block_multiplicity (e : X ≅ Y) : r.r ≫ r.i = s.r ≫ s.i := by
  have h := regular_comm k H (r.r ≫ e.hom ≫ s.i) (s.r ≫ e.inv ≫ r.i)
  simpa only [assoc, Retract.retract_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc] using h

theorem principal_unique (hr : IsRelativeCover (U) (r.i ≫ E))
    (hs : IsRelativeCover (U) (s.i ≫ E)) : r.r ≫ r.i = s.r ≫ s.i := by
  obtain ⟨e, _⟩ := hr.exists_iso (LocallyFinite.finite_length (k := k) _) hs
  exact block_multiplicity k H r s e

theorem other_block (hr : IsRelativeCover (U) (r.i ≫ E))
    (i : Indecomposable Y) (ne : r.r ≫ r.i ≠ s.r ≫ s.i) (f : Y ⟶ I) : f = 0 := by
  obtain ⟨c, rfl⟩ := block_scalar k H s f
  have z : s.i ≫ E = 0 := by
    by_contra h
    exact ne (principal_unique k H r s hr ((block_cover_iff k H s).mpr ⟨i, h⟩))
  rw [z, smul_zero]

end Diagonal

end CatLib.FiniteModuleRep
