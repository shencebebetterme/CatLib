/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:44:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.CoordinateFamilies
public import CatLib.FusionCategory.Frobenius.OrbitMembership
public import CatLib.FusionCategory.Frobenius.OrbitLinearProjection

/-! # Rank criteria for polynomial systems of relations
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Module Filter
variable {Ω I J L : Type} {x : Ω → I → ℂ}
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable [Axes X] [Axes Y] [Axes Z]
open Axes
open Growth.Torus

namespace Family

variable [FiniteDimensional ℂ X]

theorem member {a : Ω → L → X} {b : Ω → X} (h : ∀ l, Family x (fun z => a z l))
    (k : Family x b) (z) :
    ∀ᶠ w in around x z, b w ∈ Submodule.span ℂ (range (a w)) ↔
      b z ∈ Submodule.span ℂ (range (a z)) := by
  have p (i : Option L) : Family x (fun w => appendVector (a w) (b w) i) := by
    cases i
    · exact k
    exact h _
  filter_upwards [rank (a := a) h z,rank (a := fun w => appendVector (a w) (b w)) p z] with w u v
  rw [rank_test,rank_test,u,v]

theorem independent [Fintype L] {a : Ω → L → X} (h : ∀ l, Family x (fun z => a z l)) (z) :
    ∀ᶠ w in around x z, LinearIndependent ℂ (a w) ↔ LinearIndependent ℂ (a z) := by
  filter_upwards [rank (a := a) h z] with w u
  rw [linearIndependent_iff_card_eq_finrank_span,linearIndependent_iff_card_eq_finrank_span,
    Set.finrank,Set.finrank,u]

theorem nullity {A : Ω → J → X →ₗ[ℂ] Y}
    (h : ∀ i, Family x (fun z => A z i)) (z : Ω) :
    ∀ᶠ w in around x z, finrank ℂ (solutions (A w)) = finrank ℂ (solutions (A z)) := by
  let u (w : Ω) (i : J × idx Y) : Dual ℂ X := (coord i.2).comp (A w i.1)
  have a (i) : Family x (fun w => u w i) := by
    rintro ⟨j,_⟩
    exact h i.1 (j,i.2)
  have e (w : Ω) : solutions (A w) =
      (Submodule.span ℂ (range (u w))).dualCoannihilator := by
    ext v
    rw [solutions_iff,← SetLike.mem_coe,Submodule.coe_dualCoannihilator_span]
    constructor
    · rintro hv _ ⟨i,rfl⟩
      simp only [u,LinearMap.comp_apply,hv,map_zero]
    intro hv i
    apply Axes.inj
    rw [map_zero]
    exact funext fun j => hv (u w (i,j)) (mem_range_self _)
  filter_upwards [rank (a := u) a z] with w hw
  rw [e,e]
  have s := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℂ (range (u w)))
  rw [hw] at s
  exact Nat.add_left_cancel (s.trans
    (Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span ℂ (range (u z)))).symm)
end Family


theorem projected [FiniteDimensional ℂ X] {A : Ω → J → X →ₗ[ℂ] Y}
    {p : Ω → X →ₗ[ℂ] Z} (h : ∀ i, Family x (fun z => A z i)) (k : Family x p) (z) :
    ∀ᶠ w in around x z, finrank ℂ ((solutions (A w)).map (p w)) =
      finrank ℂ ((solutions (A z)).map (p z)) := by
  let B (w) : Option J → X →ₗ[ℂ] Y × Z := fun i => match i with
    | none => LinearMap.prod 0 (p w)
    | some j => LinearMap.prod (A w j) 0
  have hb (i) : Family x (fun w => B w i) := by
    refine Family.hom fun u hu => ?_
    cases i
    · exact (Family.zero (X := Y)).pair (k.app hu)
    exact ((h _).app hu).pair Family.zero
  have e (w) : solutions (B w) = solutions (A w) ⊓ (p w).ker := by
    ext v
    simp [solutions_iff,B,Option.forall,and_comm]
  filter_upwards [Family.nullity (A := A) h z,Family.nullity (A := B) hb z] with w m n
  rw [e,e] at n
  have v := image_dimension (solutions (A w)) (p w)
  rw [m,n] at v
  exact Nat.add_right_cancel (v.trans (image_dimension _ _).symm)

theorem extension [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
    {A : Ω → J → X →ₗ[ℂ] Y} {p : Ω → L → X →ₗ[ℂ] Y} {B : Ω → L → Z →ₗ[ℂ] Y}
    (h : ∀ i, Family x (fun z => A z i)) (k : ∀ i, Family x (fun z => p z i))
    (t : ∀ i, Family x (fun z => B z i)) (z) :
    ∀ᶠ w in around x z, Extends (A w) (p w) (B w) ↔ Extends (A z) (p z) (B z) := by
  let E w := extendBy (A w) (p w) (B w)
  have a (i) : Family x (fun w => E w i) := by
    refine Family.hom fun u hu => ?_
    rcases i with i|j
    · exact (h i).app hu.fst
    exact ((k j).app hu.fst).sub ((t j).app hu.snd)
  have f : Family x (fun _ => LinearMap.fst ℂ X Z) := Family.hom fun _ h => h.fst
  filter_upwards [Family.nullity (A := A) h z,projected (A := E) a f z] with w m n
  dsimp only [E] at n
  rw [extends_iff,extends_iff,m,n]
end CatLib.Frobenius.Deformation
