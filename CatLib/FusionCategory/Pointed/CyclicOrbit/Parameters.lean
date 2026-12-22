/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:55:26 +08:00
-/
module

public import CatLib.GroupTheory.AlternatingCochain
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Lagrangian parameters with cyclic support -/

@[expose] public section
noncomputable section
namespace CatLib.DoubleTriple
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {G k : Type*} [Group G] [CommGroup k]
local notation "w" => (fun _ _ _ : G => (1 : k))

variable {P : DoubleTriple (fun _ _ _ : G => (1 : k))}

theorem Alternating.subgroups (s : P.Alternating) : P.K = P.H :=
  congrArg DoubleTriple.H s.1

theorem Alternating.abelian (s : P.Alternating) : IsMulCommutative P.K := by
  exact ⟨⟨fun x y => Subtype.ext (P.commute x.property (s.subgroups ▸ y.property))⟩⟩

theorem Alternating.cyclic (s : P.Alternating) [IsCyclic P.K] (a b : G) :
    P.B a b = 1 := by
  by_cases ab : a ∈ P.K ∧ b ∈ P.H
  · have skew (x y : G) : (P.B y x)⁻¹ = P.B x y := congrArg (fun Q => Q.B x y) s.1
    let f (x : P.K) : P.K →* k := MonoidHom.mk' (fun y => P.B x y) (by
      intro y z
      have h := P.rows.mul x.property (show y.val ∈ P.H by rw [← s.subgroups]; exact y.property)
        (show z.val ∈ P.H by rw [← s.subgroups]; exact z.property)
      simpa [doubleTheta] using h.symm)
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := P.K)
    have one (x : P.K) : f g x = 1 := by
      obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
      rw [map_zpow,show f g g = 1 from s.2 _ g.property,one_zpow]
    let x : P.K := ⟨a,ab.1⟩
    let y : P.K := ⟨b,s.subgroups.symm ▸ ab.2⟩
    change f x y = 1
    obtain ⟨j,eq⟩ := Subgroup.mem_zpowers_iff.mp (hg y)
    have eg : f x g = 1 := (skew x g).symm.trans ((congrArg Inv.inv (one x)).trans inv_one)
    rw [← eq,map_zpow,eg,one_zpow]
  exact P.outside ab

variable (k) in
/-- Trivial bicharacter with prescribed commuting normal subgroups. -/
def plain (U V : Subgroup G) [U.Normal] [V.Normal]
    (c : ∀ {x y}, x ∈ U → y ∈ V → x*y=y*x) : DoubleTriple w where
  K := U
  H := V
  B _ _ := 1
  normalK := inferInstance
  normalH := inferInstance
  commute := c
  outside _ := rfl
  rows := {
    mul := by intros; simp [doubleTheta]
    invariant := by intros; simp [doubleTheta] }
  columns := {
    mul := by intros; simp [doubleTheta]
    invariant := by intros; simp [doubleTheta] }

open scoped IsMulCommutative

variable (k) in
def diagonal (U : Subgroup G) [U.Normal] [IsMulCommutative U] : DoubleTriple w :=
  plain k U U fun {x y} hx hy =>
    congrArg Subtype.val (mul_comm (⟨x,hx⟩ : U) (⟨y,hy⟩ : U))

variable (k) in
theorem diagonal_alternating (U : Subgroup G) [U.Normal] [IsMulCommutative U] :
    (diagonal k U).Alternating := by
  refine ⟨DoubleTriple.ext rfl rfl ?_,fun _ _ => rfl⟩
  funext a b
  exact inv_one

theorem Alternating.eq_diagonal (s : P.Alternating) [IsCyclic P.K] :
    letI := P.normalK
    P = diagonal k P.K := by
  let := P.normalK
  exact DoubleTriple.ext rfl s.subgroups.symm (funext fun a => funext (s.cyclic a))

end CatLib.DoubleTriple
