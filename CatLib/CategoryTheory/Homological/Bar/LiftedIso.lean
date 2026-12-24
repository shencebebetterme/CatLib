/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:20:31 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.LiftClass

/-! # Recognizing the universe lift of a complex of vector spaces
-/

@[expose] public section
noncomputable section
namespace CatLib.CochainOf
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
open HomologicalComplex
variable {k : Type*} [CommRing k] {M : ℕ → ModuleCat.{v} k}
  {N : ℕ → ModuleCat.{max u v} k}
  (d : ∀ n, M n ⟶ M (n+1)) (sq : ∀ n, d n ≫ d (n+1) = 0)
  (d' : ∀ n, N n ⟶ N (n+1)) (sq' : ∀ n, d' n ≫ d' (n+1) = 0)
  (e : ∀ n, N n ≃ₗ[k] M n)
  (he : ∀ n (x : N n), e (n+1) (d' n x) = d n (e n x))
local notation "K" => CochainComplex.of M d sq
local notation "L" => CochainComplex.of N d' sq'

/-- Give a complex in a smaller universe by specifying its coordinate
maps and its differential. -/
def liftedIso : L ≅ ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj (K) :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    (ModuleTransport.component.{u,v} (e i).symm).symm) (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      simp only [CochainComplex.of_d, CategoryTheory.Functor.mapHomologicalComplex_obj_d]
      ext x : 2
      exact congrArg ULift.up (he i x).symm)

theorem liftedIso_apply (n : ℕ) (x : N n) :
    (liftedIso d sq d' sq' e he).hom.f n x = ULift.up (e n x) := rfl

/-- An injective component induces an injection on cohomology if
all incoming boundaries in the target vanish. -/
theorem mono_of_zero_incoming {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} {X Y : HomologicalComplex C c}
    (φ : X ⟶ Y) (i j : ι) [X.HasHomology j] [Y.HasHomology j]
    [Mono (φ.f j)] (hi : c.prev j = i) (h : Y.d i j = 0) :
    Mono (homologyMap φ j) := by
  have hx : X.d i j = 0 := by
    rw [← cancel_mono (φ.f j), ← φ.comm, h, comp_zero, zero_comp]
  have := X.isIso_homologyπ i j hi hx
  have := Y.isIso_homologyπ i j hi h
  have eq : homologyMap φ j = inv (X.homologyπ j) ≫ cyclesMap φ j ≫ Y.homologyπ j := by
    rw [← homologyπ_naturality, IsIso.inv_hom_id_assoc]
  rw [eq]
  infer_instance

end CatLib.CochainOf
