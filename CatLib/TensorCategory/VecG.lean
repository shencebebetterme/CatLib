/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.Models.GradedVec.Finite
public import CatLib.CategoryTheory.Semisimple.Schur
public import CatLib.TensorCategory.Split.Semisimple
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Bundled
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open CatLib
/-! # Graded vector spaces twisted by a three-cocycle -/

universe v u

open CategoryTheory MonoidalCategory
open scoped Kronecker

namespace CatLib.FusionCategory

open GradedVect

namespace VecG

section Monomial

variable {k : Type v} [CommRing k] {G : Type u}

/-- The morphism matching two homogeneous bases along a bijection, with a scalar at each vector. -/
noncomputable def monomial {X Y : GradedVect k G} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = X.degree s) (c : X.Index → k) : X ⟶ Y :=
  open scoped Classical in
  homMk (fun s t => if e s = t then c s else 0)
    fun s t h => if_neg fun est => h (by rw [← est, he])

variable {X Y Z X' Y' Z' : GradedVect k G}

open scoped Classical in
theorem matrix_monomial (e : X.Index ≃ Y.Index) (he) (c : X.Index → k) (s : X.Index)
    (t : Y.Index) : matrix (monomial e he c) s t = if e s = t then c s else 0 :=
  rfl

theorem monomial_comp_apply (e : X.Index ≃ Y.Index) (he) (c : X.Index → k) (f : Y ⟶ Z)
    (s : X.Index) (u : Z.Index) :
    matrix (monomial e he c ≫ f) s u = c s * matrix f (e s) u := by
  classical
  simp [Matrix.mul_apply, matrix_monomial]

theorem monomial_comp_monomial (e : X.Index ≃ Y.Index) (he) (c : X.Index → k)
    (e' : Y.Index ≃ Z.Index) (he') (c' : Y.Index → k) :
    monomial e he c ≫ monomial e' he' c' =
      monomial (e.trans e') (fun s => (he' (e s)).trans (he s)) (fun s => c s * c' (e s)) := by
  classical
  ext s u
  rw [monomial_comp_apply, matrix_monomial]
  show _ = if e' (e s) = u then c s * c' (e s) else 0
  split_ifs <;> simp

theorem monomial_congr {e e' : X.Index ≃ Y.Index} (he) (he') {c c' : X.Index → k}
    (h₁ : ∀ s, e s = e' s) (h₂ : ∀ s, c s = c' s) :
    monomial e he c = monomial e' he' c' := by
  classical
  ext s t
  simp [matrix_monomial, h₁, h₂]

theorem id_eq_monomial (X : GradedVect k G) :
    𝟙 X = monomial (Equiv.refl _) (fun _ => rfl) (fun _ => 1) := by
  classical
  ext s t
  show _ = if s = t then (1 : k) else 0
  simp [matrix_id, Matrix.one_apply]

/-- The isomorphism matching two homogeneous bases along a bijection, with invertible scalars. -/
@[simps hom]
noncomputable def monomialIso {X Y : GradedVect k G} (e : X.Index ≃ Y.Index)
    (he : ∀ s, Y.degree (e s) = X.degree s) (c : X.Index → kˣ) : X ≅ Y where
  hom := monomial e he fun s => (c s : k)
  inv := monomial e.symm (fun t => by rw [← he, e.apply_symm_apply])
    fun t => ((c (e.symm t))⁻¹ : kˣ)
  hom_inv_id := by
    rw [monomial_comp_monomial, id_eq_monomial]
    exact monomial_congr _ _ (by simp) (by simp)
  inv_hom_id := by
    rw [monomial_comp_monomial, id_eq_monomial]
    exact monomial_congr _ _ (by simp) (by simp)

end Monomial

end VecG

end CatLib.FusionCategory
