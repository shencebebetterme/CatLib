/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:32:24 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.SplitGraph
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Realize

/-! # Realizing split normal abelian supports by the graph construction -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.TwoFactors
open ScalarCocycle SubgroupDatum
open scoped IsMulCommutative Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
variable {G k : Type} [Group G] [Field k] {H : Subgroup G} [H.Normal] [IsMulCommutative H]

open CategoryTheory FusionCenter DoubleTriple BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option maxRecDepth 4400
variable [IsAlgClosed k] [CharZero k] [Fintype G]
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)
local notation "h₀" => trivialTwist k G
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local instance : Finite Gᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective

namespace Projection
variable (d : Projection H) (j : scalarCocycles G kˣ)
local notation "q" => MonoidHom.rangeRestrict d.p
local notation "L" => graph (q) (q)
local notation "B" => Subtype.val (ScalarCocycle.pairing (along H.subtype j))

include d in
theorem realize (perfect : ∀ b : H, (∀ a : H, B a b = 1) → b = 1) :
    ∃ a : A, a • S₀ = (diagonal kˣ H).subcategory (h₀) := by
  let P : SubgroupDatum (trivialTwist k (G × Gᵐᵒᵖ)) := ⟨L,d.cocycle j,d.law j⟩
  have adm : Bitransitive.Admissible P.H P.ψ (left G).range (right G).range :=
    d.admissible j perfect
  obtain ⟨Q,hq,e,s,t⟩ := preimage P adm
  have eq : Q.K = H := by
    ext a
    rw [s,show P.H = (L) from rfl,left_graph,← d.kernel]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have l (x y : G) (hx : left G x ∈ P.H) (hy : left G y ∈ P.H) :
      P.ψ ⟨left G x,hx⟩ ⟨left G y,hy⟩ = 1 := by
    change B (d.part x) (MulAut.conjNormal (d.p x) (d.part (1 : G)⁻¹)) = 1
    simp
  have b : Q = diagonal kˣ H := by
    apply DoubleTriple.ext eq (hq.subgroups.symm.trans eq)
    funext x y
    change Q.B x y = 1
    by_cases m : x ∈ Q.K ∧ y ∈ Q.H
    · rw [← hq.subgroups] at m
      rw [t x ((s x).mp m.1) y ((s y).mp m.2),l,l,div_self']
    exact Q.outside m
  refine ⟨(show A from of (model P adm).transport)⁻¹,?_⟩
  rw [← b,inv_smul_eq_iff]
  exact e.symm

include d in
theorem klein {x y : H} (all : ∀ a : H, a=1 ∨ a=x ∨ a=y ∨ a=x*y)
    (ne : j.val x y ≠ j.val y x) :
    ∃ a : A, a • S₀ = (diagonal kˣ H).subcategory (h₀) := by
  apply d.realize j
  intro a h
  have l : B x y ≠ 1 := fun e => ne (div_eq_one.mp e).symm
  have r : B y x ≠ 1 := fun e => ne (div_eq_one.mp e)
  rcases all a with e|rfl|rfl|rfl
  · exact e
  · exact (r (h y)).elim
  · exact (l (h x)).elim
  · have t := h x
    have u : B x x = 1 := (ScalarCocycle.pairing (along H.subtype j)).property x
    rw [map_mul,u,one_mul] at t
    exact (l t).elim

end Projection
end CatLib.TwistedGradedVec.TwoFactors