/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:21:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DegreeTwoGenerator

/-! # Tracking a squared norm down the adjoint tower

A path starts at a chosen simple and repeatedly chooses a self-dual
constituent of its tensor square with prescribed squared norm. The sign
may be chosen anew at each step of a lift to the balanced cover.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory FusionCenter BalancedCover Tower IntrinsicSphericalization
open scoped Classical CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
variable {t : ℂ} {x y : SimpleClass C}

inductive SquarePath (t : ℂ) : SimpleClass C → ℕ → Prop where
  | zero (x : SimpleClass C) : SquarePath t x 0
  | step {x y : SimpleClass C} {n : ℕ}
      (hit : N x.rep x.rep y.rep ≠ 0) (sd : Nonempty (y.rep ≅ y.repᘁ))
      (norm : squaredNormOfIso ℂ (simpleDoubleDualIso ℂ y) = t)
      (nextPath : SquarePath t y n) : SquarePath t x (n+1)

def Persistent (t : ℂ) (x : I) : Prop := ∀ n, SquarePath t x n

private theorem advance {i j : I} {m : ℕ} (s : Nonempty (i.rep ≅ i.repᘁ))
    (hi : i ∈ (B).upperCentralSeries m) (hit : N i.rep i.rep j.rep ≠ 0) :
    j ∈ (B).upperCentralSeries (m+1) := by
  refine BasedRingData.Generated.of_mem ⟨i,hi,?_⟩
  have e : (B).dual i = i := by
    let := simple_rightDual ℂ i.rep
    change SimpleClass.of (i.repᘁ : C) = i
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨s.some.symm⟩
  rw [e]
  exact (Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr hit)

theorem Persistent.stage (path : Persistent t x) (sd : Nonempty (x.rep ≅ x.repᘁ)) (n : ℕ) :
    ∃ a ∈ (B).upperCentralSeries n, IntrinsicSphericalization.simpleDimension C a ^ 2 = t := by
  have aux (k : ℕ) {i : I} (p : SquarePath t i (k+1)) (s : Nonempty (i.rep ≅ i.repᘁ))
      (m : ℕ) (hi : i ∈ (B).upperCentralSeries m) :
      ∃ a ∈ (B).upperCentralSeries (m+k+1), IntrinsicSphericalization.simpleDimension C a ^ 2 = t := by
    induction k generalizing i m with
    | zero =>
      cases p with
      | step hit self norm rest =>
        rw [norm_eq C] at norm
        exact ⟨_,advance s hi hit,norm⟩
    | succ k ih =>
      cases p with
      | step hit self norm rest =>
        rw [show m + (k+1) = (m+1)+k by omega]
        exact ih rest self (m+1) (advance s hi hit)
  cases n with
  | zero =>
    obtain ⟨a,_,ha⟩ := aux 0 (path 1) sd 0 (Set.mem_univ _)
    exact ⟨a,Set.mem_univ _,ha⟩
  | succ n => simpa using aux n (path (n+1)) sd 0 (Set.mem_univ _)

theorem square_lift (b : Bool) (hit : N x.rep x.rep y.rep ≠ 0) :
    ∃ c, N (simpleClasses C (b,x)).rep (simpleClasses C (b,x)).rep
      (simpleClasses C (c,y)).rep ≠ 0 := by
  by_contra! all
  apply hit
  rw [← signMultiplicity_add]
  have eq (c : Bool) := all c
  have z (c : Bool) : signMultiplicity C c x x y = 0 := by
    specialize eq c
    rw [fusionMultiplicity_congr ℂ (signedObjectIso C b x) (signedObjectIso C b x)
      (signedObjectIso C c y),cover_multiplicity] at eq
    cases b <;> cases c <;> exact eq
  rw [z,z,zero_add]

theorem Persistent.cover [Fintype (SimpleClass (Cover C))] (path : Persistent t x) (b : Bool) :
    Persistent t (simpleClasses C (b,x)) := by
  intro n
  have h := path n
  clear path
  induction h generalizing b with
  | zero => exact .zero _
  | @step i j _ hit sd norm _ ih =>
    obtain ⟨c,hc⟩ := square_lift b hit
    refine .step hc (signed_selfDual c j sd.some) ?_ (ih c)
    rw [squaredNorm_eq_pivotal_sq _ (coverPivotal_spherical C),signed_square c j (simpleDoubleDualIso ℂ j)]
    exact norm

end CatLib.Frobenius.DeligneExchange
