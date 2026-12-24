/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:11:35 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Differential
public import CatLib.CategoryTheory.Homological.ModuleTransport
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The bar comparison for Davydov–Yetter cohomology

For a monoidal functor with a centralizer, the comparison is linear
over any ring of scalars for the target. It does not require exactness,
semisimplicity or finiteness. See Gainutdinov–Haferkamp–Schweigert,
Theorem 3.11, and Faitg–Gainutdinov–Schweigert, §4.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RightRigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

/-- Natural cochains with the given central coefficients. -/
abbrev term (n : ℕ) : ModuleCat.{max u v} k :=
  ModuleCat.of k (cochains F n A.1 (𝟙_ D) B.1 k)

local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p)) A
local notation "E" => fun n => comparison k p n A B

/-- The usual coboundary on multilinear natural transformations. -/
abbrev d (n : ℕ) : term k A B n ⟶ term k A B (n+1) :=
  ModuleTransport.differential.{u,v} (V := term k A B) ((R).differential k B) (E) n

theorem d_apply (n : ℕ) (t : term k A B n) :
    (d k p A B n t).val = differential A B t.val := by
  let f := (comparison k p n A B).symm t
  change read p (n+1) A B ((R).d (n+1) ≫ f) = _
  rw [show (R).d (n+1) = CatLib.Bar.d (comonad p).ε (n+1) A from rfl, read_d]
  rw [← comparison_apply k]
  exact congrArg (fun s : term k A B n => differential A B s.val)
    ((comparison k p n A B).apply_symm_apply t)

/-- Conventional cochains, with both coefficient faces. -/
abbrev complex : CochainComplex (ModuleCat.{max u v} k) ℕ :=
  ModuleTransport.complex.{u,v} (V := term k A B) ((R).differential k B)
    ((R).differential_sq k B) (E)

/-- The comparison of cochain complexes, GHS Theorem 3.11. -/
def comparisonIso :
    ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj
      (CatLib.Bar.complex (comonad p).ε A k B) ≅ complex k p A B :=
  ModuleTransport.iso.{u,v} (V := term k A B) ((R).differential k B)
    ((R).differential_sq k B) (E)

/-- The induced identification of comonad and Davydov–Yetter cohomology. -/
def cohomologyEquiv (n : ℕ) :
    (CatLib.Bar.complex (comonad p).ε A k B).homology n ≃ₗ[k]
      (complex k p A B).homology n :=
  ModuleTransport.homologyEquiv.{u,v} (V := term k A B) ((R).differential k B)
    ((R).differential_sq k B) (E) n

/-- The centralizer realizes the comparison, but the differential
is independent of its choice. -/
theorem d_eq (q : HopfDouble.Relative F) :
    d k p A B = d k q A B := by
  funext n
  ext t : 2
  apply Subtype.ext
  exact (d_apply k p A B n t).trans (d_apply k q A B n t).symm

theorem complex_eq (q : HopfDouble.Relative F) :
    complex k p A B = complex k q A B := by
  unfold complex ModuleTransport.complex
  congr 1
  exact d_eq k p A B q

end CatLib.DavydovYetter.Bar
