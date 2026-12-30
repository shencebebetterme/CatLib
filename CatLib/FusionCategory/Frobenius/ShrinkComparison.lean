/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:48:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShrinkWeights
public import CatLib.FusionCategory.Frobenius.MomentFormula

/-! # Descent of cohomological comparison from a smaller open

It suffices to have point tests on the smaller open together with
one test per extra divisor. No splitting of the quotient is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000


variable {A B Q U V : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V]
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  {D : Set B} {q p ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

namespace FrobeniusMap

variable (F : FrobeniusMap j k s t)
  {L : Set (A × ℕ)} {E : Set (U × ℕ)} {a : A}
  {m : ℕ} [Fact m.Prime] {ι : ℂ ≃+* PadicAlgCl m}

def restrictTests (t : A →* U) (pts : ∀ x n, (x,n) ∈ L → (t x,n) ∈ E) :
    (E → ℕ+ → ℂ) →+ (L → ℕ+ → ℂ) where
  toFun f x := f ⟨(t x.val.1,x.val.2),pts _ _ x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace B]
  [T2Space U] [IsTopologicalGroup U] [CompactSpace Q]

theorem recover_of_open {P : PointSumMap L} (pts : ∀ x n, (x,n) ∈ L → (t x,n) ∈ E)
    (h : F.source.Recovers κ.toRingHom P a) :
    F.target.Recovers κ.toRingHom (P.comp (restrictTests t pts)) (t a) := by
  intro V _ _ _ ρ c R hr b
  have u : BoundedOver L (pull ρ t) R := fun x n m => b _ _ (pts x n m)
  have eq : restrictTests t pts (pointMoments E ρ) = pointMoments L (pull ρ t) := by
    funext x n
    change character ρ (t x.val.1 ^ n.val) = character ρ (t (x.val.1 ^ n.val))
    rw [map_pow t]
  rw [← F.target.invariant_pull F.source t F.geom_range ρ a,AddMonoidHom.comp_apply,eq]
  exact h (F.cont c) hr u

variable [T2Space Q]

theorem compare_of_open (h : TameKernel p s D) (hp : ℓ.Coprime p) (hm : m.Coprime p)
    (hq : 1 < q) (tests : F.DivisorTests D E q a)
    (pts : ∀ x n, (x,n) ∈ L → (t x,n) ∈ E)
    (comp : F.source.ComparesFirst κ.toRingHom ι.toRingHom L a (middleRadius q)) :
    F.target.ComparesFirst κ.toRingHom ι.toRingHom E (t a) (middleRadius q) := by
  intro V W _ _ _ _ _ _ ρ τ c d u v r b e
  have i : InvariantProjections (pull (pull ρ t) j) := by
    rw [F.agrees]
    exact u.of_surjective F.surj
  have i' : InvariantProjections (pull (pull τ t) j) := by
    rw [F.agrees]
    exact v.of_surjective F.surj
  obtain ⟨_,_,eq⟩ := comp (F.cont c) (F.cont d) i i'
    (fun x n m => r _ _ (pts x n m)) (fun x n m => b _ _ (pts x n m))
    (fun x n m => e _ _ (pts x n m))
  have : FiniteDimensional ℂ (adicH1 κ.toRingHom (pull ρ k)) :=
    Module.Finite.of_injective _ (F.injective ρ κ.toRingHom)
  have : FiniteDimensional ℂ (adicH1 ι.toRingHom (pull τ k)) :=
    Module.Finite.of_injective _ (F.injective τ ι.toRingHom)
  refine ⟨inferInstance,inferInstance,?_⟩
  rw [F.shrink_roots h hp hq tests c r,F.shrink_roots h hm hq tests d b,eq]

end FrobeniusMap

end CatLib.Frobenius.External.Companion
