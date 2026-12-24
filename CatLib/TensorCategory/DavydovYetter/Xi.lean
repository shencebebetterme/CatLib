/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:12:39 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.BarDuality
public import CatLib.TensorCategory.DavydovYetter.CoefficientMaps
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Duality in Davydov–Yetter cochains

Equations (52)–(53) of Faitg, Gainutdinov and Schweigert.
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
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "J" => 𝟙_ (RelativeCenter F)

/-- Move the left dual of the second coefficient through the input letters. -/
def xi : term k A B n ≃ₗ[k] term k (A ⊗ ᘁB) (J) n :=
  (comparison k p n A B).symm.trans
    ((barDuality k p A B n).trans (comparison k p n _ _))

theorem xi_comparison (f : source p n A ⟶ B) :
    xi k p A B n (comparison k p n A B f) =
      comparison k p n _ _ (barDuality k p A B n f) := by
  simp only [xi, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- Component formula for arbitrary cochains, before imposing closedness. -/
theorem xi_apply (t : term k A B n) :
    (xi k p A B n t).val = post (ε_ (ᘁB.1) B.1) (through (ᘁB) t.val) := by
  obtain ⟨f, rfl⟩ := (comparison k p n A B).surjective t
  rw [xi_comparison, comparison_apply, comparison_apply, barDuality_apply, ← assoc,
    read_post, read_projection]
  rfl

theorem xi_d (t : term k A B n) :
    d k p (A ⊗ ᘁB) (J) n (xi k p A B n t) =
      xi k p A B (n+1) (d k p A B n t) := by
  obtain ⟨f, rfl⟩ := (comparison k p n A B).surjective t
  rw [xi_comparison, d_comparison, d_comparison, xi_comparison, barDuality_d]

/-- The explicit cochain isomorphism underlying the first half of (51). -/
def xiIso : complex k p A B ≅ complex k p (A ⊗ ᘁB) (J) :=
  HomologicalComplex.Hom.isoOfComponents (fun j => (xi k p A B j).toModuleIso)
    (by
      intro i j h
      change i+1 = j at h
      subst j
      simp only [complex, ModuleTransport.complex, CochainComplex.of_d]
      ext t : 2
      exact xi_d k p A B i t)

/-- In particular the formula is independent of the coends chosen. -/
theorem xi_eq (q : HopfDouble.Relative F) : xi k p A B n = xi k q A B n := by
  apply LinearEquiv.ext
  intro t
  exact Subtype.ext ((xi_apply k p A B n t).trans (xi_apply k q A B n t).symm)

end CatLib.DavydovYetter.Bar
