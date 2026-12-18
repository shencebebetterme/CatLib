/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:02:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.UnitFibonacci
public import CatLib.FusionCategory.Frobenius.CubicExclusion
public import CatLib.FusionCategory.Frobenius.JointObstruction

/-! # Excluding small missing orbits using a realized cubic subcategory

No multiplicity or linear independence hypothesis is needed in this
test. The two fusion factors need not centralize each other.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open DeligneExchange
local notation "M" => simpleFusionMatrix ℂ
local notation "e₀" => fusionUnitClass (C := C) ℂ

open RankThree PrimeOrbit
variable {S : ClosedSimpleClasses ℂ C}

theorem ThreeTable.second_stage (t : ThreeTable S .evenSU2Five) (n : ℕ) :
    t.atLabel 2 ∈ T n := by
  apply (both_factors (a := t.atLabel 1) (b := t.atLabel 2) _ _ n).2
  · apply (Perron.occurs ..).mpr
    exact Nat.cast_ne_zero.mpr ((t.mult 1 2 1).trans_ne (by decide))
  apply (Perron.occurs ..).mpr
  exact Nat.cast_ne_zero.mpr ((t.mult 1 2 2).trans_ne (by decide))

include hs in
theorem ThreeTable.cubic_inside (t : ThreeTable S .evenSU2Five) (n : ℕ) (x : I) :
    t.atLabel 2 ∈ unitActors n x := by
  refine ⟨t.second_stage n,fun i _ j occ => ?_⟩
  have mem : j ∈ orbit (B) S.mem i := ⟨_,(t.labels 2).property,occ⟩
  exact ⟨ratio_of_unit p hs S mem (t.cubic_unit p rfl i),
    ratio_of_unit p hs S (back (B) (closed_labels S) mem) (t.cubic_unit p rfl j)⟩

include hs in
theorem ThreeTable.cubic_motion (t : ThreeTable S .evenSU2Five) :
    DyadicMotion (d (t.atLabel 2) ^ 2) := by
  have y := t.character p 2 2
  have xy := t.character p 1 2
  simp [table,selfDualTable,Fin.sum_univ_three,t.unit_value p] at y xy
  rw [← pivotal_square p hs]
  apply DyadicMotion.cubic (pivotalDimension_isIntegral ℂ p _)
  linear_combination (pivotalDimension ℂ p (t.atLabel 2).rep - 1) * y + xy

def HasCubic (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] : Prop :=
  ∃ S : ClosedSimpleClasses ℂ C, Nonempty (ThreeTable S .evenSU2Five)

variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l : ℕ}

include hs in
theorem moving_both (h : FibonacciLoop a) (k : ReductionKernel s V Q)
    (test : Test V l) (out : x ∉ V)
    (hb : b ∈ unitActors (n+1) x) (motion : DyadicMotion (d b ^ 2)) :
    6 ≤ (survivors V n x).card ∧
    (survivors V n x).card + 6 ≤ (univ.filter (· ∈ piece C (n+1) x)).card := by
  obtain ⟨σ,move⟩ := motion
  apply six_both p hs h k test out hb σ
  intro eq
  apply move 2
  rw [show 2^2 = (4 : ℕ) from rfl,map_pow,eq]

include hs in
theorem cubic_both (h : FibonacciLoop a) (k : ReductionKernel s V Q)
    (test : Test V l) (out : x ∉ V) (n : ℕ) (cubic : HasCubic C) :
    6 ≤ (survivors V n x).card ∧
    (survivors V n x).card + 6 ≤ (univ.filter (· ∈ piece C (n+1) x)).card := by
  obtain ⟨S,⟨t⟩⟩ := cubic
  exact moving_both p hs h k test out (t.cubic_inside p hs _ _) (t.cubic_motion p hs)

include hs in
theorem of_cubic_orbit (h : FibonacciLoop a) (cubic : HasCubic C)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (small : (univ.filter (· ∈ piece C (n+1) x)).card < 12) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,Q,hw,_,hx,k⟩ := Residue.common_kernel p hs s x fail
  obtain ⟨q,test⟩ := common_prime hw
  have out : x ∉ {i | w i ≠ 0} := fun hit => hit hx
  obtain ⟨lo,hi⟩ := cubic_both p hs h k test out n cubic
  omega

end OrbitDegree
end CatLib.Frobenius.Tower
