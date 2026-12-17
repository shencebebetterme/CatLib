/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:19:05 +08:00
-/
module

public import CatLib.Modular.CongruenceDescent
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-! # Congruence at level two for representations of the modular group -/

@[expose] public section
namespace CatLib.CongruenceProjection
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
variable {G : Type*} [Group G]

private theorem six_words (a b : G) (aa : a*a=1) (bb : b*b=1) (braid : a*b*a=b*a*b)
    {x : G} (hx : x ∈ Subgroup.closure ({a,b} : Set G)) :
    x=1 ∨ x=a ∨ x=b ∨ x=a*b ∨ x=b*a ∨ x=a*b*a := by
  let P (y : G) := y=1 ∨ y=a ∨ y=b ∨ y=a*b ∨ y=b*a ∨ y=a*b*a
  have aax (z : G) : a*(a*z)=z := by rw [←mul_assoc,aa,one_mul]
  have bbx (z : G) : b*(b*z)=z := by rw [←mul_assoc,bb,one_mul]
  have A {y} (h : P y) : P (a*y) := by
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [P,aa,aax,mul_assoc]
  have B {y} (h : P y) : P (b*y) := by
    have bab : b*(a*b) = a*(b*a) := by simpa only [mul_assoc] using braid.symm
    have baba : b*(a*(b*a))=a*b := by rw [←bab,bbx]
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [P,bb,bbx,mul_assoc,bab,baba]
  have step {z : G} (hz : z ∈ ({a,b} : Set G)) {y} (hy : P y) : P (z*y) := by
    rcases hz with rfl|mem
    · exact A hy
    · exact (Set.mem_singleton_iff.mp mem) ▸ B hy
  apply Subgroup.closure_induction_left (p:=fun y _ => P y) (Or.inl rfl)
    (fun z hz _ _ => step hz) _ hx
  intro z hz y _ hy
  rcases hz with rfl|mem
  · rw [inv_eq_of_mul_eq_one_right aa]
    exact A hy
  · obtain rfl := Set.mem_singleton_iff.mp mem
    rw [inv_eq_of_mul_eq_one_right bb]
    exact B hy

/-- An action of SL₂(ℤ) factors through reduction mod 2 as soon as T² acts
trivially. This applies to representations in any group. -/
theorem gamma_two_le_ker_of_translation_sq (ρ : SL(2,ℤ) →* G) (tt : ρ T * ρ T = 1) :
    CongruenceSubgroup.Gamma 2 ≤ ρ.ker := by
  let π := reduction 2
  let F := π.prod ρ
  let a := F S
  let b := F T
  have t2 : (π T)*(π T)=1 := by decide
  have bb : b*b=1 := Prod.ext t2 tt
  have rel : S*T*S = T⁻¹*S*T⁻¹ := by decide
  have braid : a*b*a=b*a*b := by
    have h := congrArg F rel
    simpa only [map_mul,map_inv,show (F T)⁻¹ = F T from inv_eq_of_mul_eq_one_right bb] using h
  have flip : (a*b)*a = b*(a*b) := braid.trans (mul_assoc ..)
  have aa : a*a=1 := by
    apply mul_left_cancel (a:=a*b)
    calc
      (a*b)*(a*a) = b*(b*(a*b)) := by rw [←mul_assoc,flip,mul_assoc,flip]
      _ = (a*b)*1 := by rw [←mul_assoc,bb,one_mul,mul_one]
  intro g hg
  have mem : F g ∈ Subgroup.closure ({a,b} : Set (SL(2,ZMod 2) × G)) := by
    have claim : (⊤ : Subgroup SL(2,ℤ)) ≤ (Subgroup.closure ({a,b} : Set _)).comap F := by
      rw [←SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
      rintro z (rfl|hz)
      · exact Subgroup.subset_closure (Set.mem_insert a _)
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    exact claim (Subgroup.mem_top g)
  have one : π g = 1 := hg
  rcases six_words a b aa bb braid mem with h|h|h|h|h|h
  · exact congrArg Prod.snd h
  all_goals
    have bad := one.symm.trans (congrArg Prod.fst h)
    exact absurd bad (by simp only [π,F,a,b,Prod.fst_mul,MonoidHom.prod_apply]; decide)

end CatLib.CongruenceProjection
