/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:31:25 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Graph
public import CatLib.GroupTheory.OrderEight.KleinRestriction
public import CatLib.GroupTheory.RootableUnits

/-! # Self-duality of a split normal subgroup by a scalar commutator -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.TwoFactors
open ScalarCocycle SubgroupDatum
open scoped IsMulCommutative Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {G k : Type} [Group G] [Field k] {H : Subgroup G} [H.Normal] [IsMulCommutative H]

structure Projection (H : Subgroup G) where
  p : G →* G
  idempotent : ∀ g, p (p g) = p g
  kernel : ∀ g, p g = 1 ↔ g ∈ H

namespace Projection
variable (d : Projection H) (j : scalarCocycles G kˣ)
local notation "q" => MonoidHom.rangeRestrict d.p
local notation "L" => graph (q) (q)
local notation "B" => Subtype.val (pairing (along H.subtype j))

def part (a : G) : H := ⟨a * (d.p a)⁻¹,(d.kernel _).mp (by
  rw [map_mul,map_inv,d.idempotent,mul_inv_cancel])⟩

omit [IsMulCommutative H] in
theorem part_mul (a b : G) :
    d.part (a*b) = d.part a * MulAut.conjNormal (d.p a) (d.part b) := by
  apply Subtype.ext
  simp only [part,map_mul,mul_inv_rev,Subgroup.coe_mul,MulAut.conjNormal_apply]
  group

omit [H.Normal] [IsMulCommutative H] in
theorem part_mem (a : H) : d.part a = a := by
  apply Subtype.ext
  simp [part,(d.kernel _).mpr a.property]

omit [H.Normal] [IsMulCommutative H] in
@[simp] theorem part_one : d.part 1 = 1 := d.part_mem 1

def cocycle (a b : L) : kˣ :=
  B (d.part a.val.1) (MulAut.conjNormal (d.p a.val.1) (d.part b.val.2.unop⁻¹))

variable [IsAlgClosed k]

theorem invariant (g : G) (a b : H) :
    B (MulAut.conjNormal g a) (MulAut.conjNormal g b) = B a b := by
  let := rootableByUnitsOfIsAlgClosed k
  exact congrArg (fun f : alternatingPairs H kˣ => f.val a b)
    ((pairing_eq_iff _ _).mpr (along_inner H.subtype g j))

theorem law : IsSubgroupAlgebraCochain (fun _ _ _ => 1) (L) (d.cocycle j) := by
  intro x y z
  have e : d.p y.val.2.unop⁻¹ = d.p y.val.1 := congrArg Subtype.val y.property.symm
  rw [one_mul]
  simp only [cocycle,Subgroup.coe_mul,Prod.fst_mul,Prod.snd_mul,MulOpposite.unop_mul,
    mul_inv_rev,part_mul,map_mul,MulAut.mul_apply,MonoidHom.mul_apply,e,invariant]
  simp only [mul_left_comm,mul_comm]

omit [IsAlgClosed k] in
theorem axes (a b : H) (ha : left G a ∈ L) (hb : right G b ∈ L) :
    d.cocycle j ⟨left G a,ha⟩ ⟨right G b,hb⟩ = B a b ∧
    d.cocycle j ⟨right G b,hb⟩ ⟨left G a,ha⟩ = 1 := by
  change B (d.part a) (MulAut.conjNormal (d.p a) (d.part (b.val⁻¹)⁻¹)) = B a b ∧
    B (d.part 1) (MulAut.conjNormal (d.p 1) (d.part (1 : G)⁻¹)) = 1
  simp [part_mem,(d.kernel _).mpr a.property]

theorem admissible [Finite G] [CharZero k] (perfect : ∀ b : H, (∀ a : H, B a b = 1) → b = 1) :
    Bitransitive.Admissible (L) (d.cocycle j) (left G).range (right G).range := by
  apply graph_admissible (q) (q) d.p.rangeRestrict_surjective _ (d.law j)
  intro b hb s
  let y : H := ⟨b,(d.kernel b).mp (congrArg Subtype.val hb)⟩
  suffices y=1 from congrArg Subtype.val this
  apply perfect
  intro a
  have ha : (q) a = 1 := Subtype.ext ((d.kernel _).mpr a.property)
  have e := d.axes j a y ((left_graph _ _ _).mpr ha) ((right_graph _ _ _).mpr hb)
  exact e.1.symm.trans ((s _ ha).trans e.2)

end Projection
end CatLib.TwistedGradedVec.TwoFactors