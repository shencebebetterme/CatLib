/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:35:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SquareRestriction

/-! # Reaching a self-dual Fibonacci loop

The signs on the two inputs to a tensor square cancel. Once a base
label occurs in its own square, one of its lifts occurs both in its
own square and in the square of the other lift.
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
local notation "f" => Perron.f

structure FibonacciLoop (x : I) : Prop where
  self : Nonempty (x.rep ≅ x.repᘁ)
  hit : N x.rep x.rep x.rep ≠ 0
  fp : f x ^ 2 = 1 + f x

inductive ReachesLoop : SimpleClass C → Prop where
  | here {i : SimpleClass C} (loop : FibonacciLoop i) : ReachesLoop i
  | step {i j : SimpleClass C} (hit : N i.rep i.rep j.rep ≠ 0) (tail : ReachesLoop j) :
      ReachesLoop i

omit [Fintype (SimpleClass C)] in
theorem ReachesLoop.exists (path : ReachesLoop x) : ∃ a : I, FibonacciLoop a := by
  induction path with
  | here h => exact ⟨_,h⟩
  | step _ _ ih => exact ih

theorem FibonacciLoop.stage (loop : FibonacciLoop x) (n : ℕ) :
    x ∈ (B).upperCentralSeries n := by
  induction n with
  | zero => exact Set.mem_univ _
  | succ n ih =>
    refine BasedRingData.Generated.of_mem ⟨x,ih,?_⟩
    have e : (B).dual x = x := by
      let := simple_rightDual ℂ x.rep
      change SimpleClass.of (x.repᘁ : C) = x
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨loop.self.some.symm⟩
    rw [e]
    exact (Perron.occurs ..).mpr (Nat.cast_ne_zero.mpr loop.hit)

theorem ReachesLoop.cover [Fintype (SimpleClass (Cover C))] (path : ReachesLoop x) (b : Bool) :
    ReachesLoop (simpleClasses C (b,x)) := by
  induction path generalizing b with
  | @here i loop =>
    obtain ⟨c,hc⟩ := square_lift b loop.hit
    refine .step hc (.here ⟨signed_selfDual c i loop.self.some,?_,?_⟩)
    · rw [fusionMultiplicity_congr ℂ (signedObjectIso C b i) (signedObjectIso C b i)
        (signedObjectIso C c i),cover_multiplicity,Bool.xor_self] at hc
      rw [fusionMultiplicity_congr ℂ (signedObjectIso C c i) (signedObjectIso C c i)
        (signedObjectIso C c i),cover_multiplicity,Bool.xor_self]
      exact hc
    have eq : f (simpleClasses C (c,i)) = f i := by
      let F : Cover C ⥤ C := SphericalCover.forget
        (SphericalCover.fourthSquare (BalancedCover.comparison (C := C)))
      unfold Perron.f
      rw [fusionFPDim_iso ℂ (signedObjectIso C c i),
        ← fusionFPDim_map ℂ F (fun _ _ => Iso.refl _) (Iso.refl _)]
      cases c <;> rfl
    rw [eq,loop.fp]
  | step hit _ ih =>
    obtain ⟨c,hc⟩ := square_lift b hit
    exact .step hc (ih c)

theorem ReachesLoop.restrict (path : ReachesLoop x) (S : ClosedSimpleClasses ℂ C)
    [Fintype (SimpleClass S.Category)] {z : SimpleClass S.Category}
    (iso : S.property.ι.obj z.rep ≅ x.rep) : ReachesLoop z := by
  let F : S.Category ⥤ C := S.property.ι
  have label {i : I} {u : SimpleClass S.Category} (e : F.obj u.rep ≅ i.rep) :
      (S.simpleEquiv u).val = i := by
    let a : (S.simpleEquiv u).val.rep ≅ i.rep := S.underlyingRepIso u ≪≫ e
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨a⟩
  induction path generalizing z with
  | @here i loop =>
    refine .here ⟨⟨F.preimageIso (iso ≪≫ loop.self.some ≪≫ dualIso iso ≪≫
      PivotalTransport.dualComparison F z.rep)⟩,?_,?_⟩
    · rw [S.multiplicity,label iso]
      exact loop.hit
    have fp : f z = f i := by
      unfold Perron.f
      rw [← fusionFPDim_map ℂ F (fun _ _ => Iso.refl _) (Iso.refl _),fusionFPDim_iso ℂ iso]
    rw [fp,loop.fp]
  | @step i j hit _ ih =>
    have mem : S.mem i := (label iso) ▸ (S.simpleEquiv z).property
    have mj : S.mem j := (closed_labels S).mul mem mem ((Perron.occurs ..).mpr
      (Nat.cast_ne_zero.mpr hit))
    obtain ⟨u,hu⟩ := S.simpleEquiv.surjective ⟨j,mj⟩
    let e : F.obj u.rep ≅ j.rep := by
      have a := S.underlyingRepIso u
      rw [hu] at a
      exact a.symm
    exact .step (j := u) (by rw [S.multiplicity,label iso,label e]; exact hit) (ih e)

end CatLib.Frobenius.DeligneExchange
