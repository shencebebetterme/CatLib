/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:43:55 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Generator
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.Finiteness.Prod


/-! # What the reverse adjunction would force

If induction were also right adjoint, its counit at V would contract
the outer factors against a single functional and leave V unchanged.
The triangle at the regular bimodule would then express the identity
of R as a finite sum of rank-one operators.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
variable {n : ℕ}

namespace Reverse

/-- Factorization through some finite projective module. -/
def Factors (k : Type u) [CommRing k] {R : Type u} [AddCommGroup R] [Module k R]
    (u : R → R) : Prop :=
  ∃ (P : ModuleCat.{u} k) (_ : Module.Finite k P) (_ : Module.Projective k P)
    (i : R →ₗ[k] P) (p : P →ₗ[k] R), ∀ x, p (i x) = u x

variable {V : Type u} [AddCommGroup V] [Module k V]

theorem Factors.add {u v : V → V} (h : Factors k u) (g : Factors k v) :
    Factors k (fun x => u x + v x) := by
  obtain ⟨P,hP,eP,i,p,hi⟩ := h
  obtain ⟨Q,hQ,eQ,j,q,hj⟩ := g
  refine ⟨ModuleCat.of k (P × Q), inferInstanceAs (Module.Finite k (P × Q)),
    inferInstanceAs (Module.Projective k (P × Q)), i.prod j, p.coprod q, fun x => ?_⟩
  exact congrArg₂ (· + ·) (hi x) (hj x)

theorem Factors.identity (h : Factors k (fun x : V => x)) :
    Module.Finite k V ∧ Module.Projective k V := by
  obtain ⟨P,hP,eP,i,p,hi⟩ := h
  exact ⟨Module.Finite.of_surjective p (fun x => ⟨i x, hi x⟩),
    Module.Projective.of_split i p (LinearMap.ext hi)⟩

variable (adj : forget k R ⊣ induce k R)

/-- The counit is determined by the case V = k. -/
theorem contract (V : ModuleCat.{u} k) (a b : R) (v : V) :
    (adj.counit.app V).hom ((a ⊗ₜ[k] v) ⊗ₜ[k] b) =
      (show k from (adj.counit.app (ModuleCat.of k k)).hom ((a ⊗ₜ[k] (1 : k)) ⊗ₜ[k] b)) • v := by
  let f : ModuleCat.of k k ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)
  have e := adj.counit.naturality f
  change ((Frobenius.Hochschild.freeBimodFunctor (object k R)).map f).hom ≫ _ =
    adj.counit.app _ ≫ f at e
  rw [Frobenius.Hochschild.freeBimodFunctor_map] at e
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) ((a ⊗ₜ[k] (1 : k)) ⊗ₜ[k] b)
  change (adj.counit.app V).hom ((a ⊗ₜ[k] ((1 : k) • v)) ⊗ₜ[k] b) = _ at h
  rw [one_smul] at h
  exact h

local notation "M" => Functor.obj (induce k R) (object k R)

theorem outer (r a v b : R) :
    left (M) r ((a ⊗ₜ[k] v) ⊗ₜ[k] b) = ((r*a) ⊗ₜ[k] v) ⊗ₜ[k] b := rfl

theorem factors (t : (M).X) :
    Factors k (fun r : R => (adj.counit.app (object k R)).hom (left (M) r t)) := by
  change (R ⊗[k] R) ⊗[k] R at t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | tmul x b =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, map_add]
      exact hx.add hy
    | tmul a v =>
      let f := (((TensorProduct.mk k (R ⊗[k] k) R).flip b).comp
        ((TensorProduct.mk k R k).flip 1)).comp (LinearMap.mulRight k a)
      let g := (adj.counit.app (ModuleCat.of k k)).hom.comp f
      refine ⟨ModuleCat.of k k, inferInstanceAs (Module.Finite k k),
        inferInstanceAs (Module.Projective k k), g, LinearMap.toSpanSingleton k R v, fun r => ?_⟩
      exact (contract adj (object k R) (r*a) b v).symm

include adj in
theorem finite_projective : Module.Finite k R ∧ Module.Projective k R := by
  let e : 𝟙_ (Modules k R) ⟶ (M) := adj.unit.app (𝟙_ (Modules k R))
  have t := factors adj (underlying e (1 : R))
  have q (r : R) : (adj.counit.app (object k R)).hom
      (left (M) r (underlying e (1 : R))) = r := by
    have h : underlying e r = left (M) r (underlying e (1 : R)) := by
      have h' := map_left e r (1 : R)
      rw [unit_left, mul_one] at h'
      exact h'
    rw [← h]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (adj.left_triangle_components (𝟙_ (Modules k R)))) r
  simp_rw [q] at t
  exact t.identity

/-- A counterexample to the right-adjoint assertion, even over fields. -/
theorem polynomial (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ Nonempty (forget k (Polynomial k) ⊣ induce k (Polynomial k)) :=
  fun ⟨h⟩ => Polynomial.not_finite (finite_projective h).1

end Reverse

end CatLib.BimodulePowers
