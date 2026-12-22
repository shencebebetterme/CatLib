/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:04:27 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CyclicOrbit.Affine
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Complement
public import CatLib.FusionCategory.Pointed.Bitransitive.Preimage
public import CatLib.GroupTheory.Dihedral.Rotations
import Mathlib.Tactic.Ring

/-! # Realization of cyclic supports by affine actions -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open TwistedGradedVec.SubgroupDatum
open scoped Classical IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
local notation "h₀" => trivialTwist k G
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "V" => Untwisted k G
local notation "Sub" => ClosedSimpleClasses k (Center (Untwisted k G))


namespace TwistedGradedVec
open DoubleTriple BraidedAutEquivClass FiniteGroupRepresentations
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) G)

namespace TwoFactors

variable (k)
local instance : Finite Gᵐᵒᵖ := Finite.of_injective MulOpposite.unop MulOpposite.unop_injective

theorem realize (P : SubgroupDatum (trivialTwist k (G × Gᵐᵒᵖ)))
    (adm : Bitransitive.Admissible P.H P.ψ (left G).range (right G).range)
    (U : Subgroup G) [U.Normal] [IsCyclic U] (u : ∀ x, left G x ∈ P.H ↔ x ∈ U) :
    ∃ a : A, a • S₀ = (diagonal kˣ U).subcategory (h₀) := by
  obtain ⟨Q,hq,e,d,_⟩ := preimage P adm
  have eq : Q.K = U := Subgroup.ext fun x => (d x).trans (u x)
  subst U
  refine ⟨(show A from of (model P adm).transport)⁻¹,?_⟩
  rw [inv_smul_eq_iff]
  exact e.symm.trans (congrArg (fun t : DoubleTriple w =>
    (show A from of (model P adm).transport) • (show Sub from t.subcategory (h₀))) hq.eq_diagonal)

end TwoFactors
end TwistedGradedVec

namespace Dihedral
open DihedralGroup TwistedGradedVec.TwoFactors DoubleTriple
variable {n : ℕ}
local notation "D" => DihedralGroup n

def action : Affine (D) (ZMod n) where
  shift
    | r i => i
    | sr i => -i
  scale := { toFun := fun x => match x with
               | r _ => (1 : ZMod n)
               | sr _ => -1
             map_one' := rfl
             map_mul' := by rintro (i|i) (j|j) <;> simp }
  law := by
    rintro (i|i) (j|j) <;> simp <;> ring

variable [NeZero n] {U W : Subgroup (DihedralGroup n)}
local notation "π" => QuotientGroup.mk' U

theorem dual_scale [U.Normal] (le : U ≤ rotations n) (x y : D) (e : π x = π y) :
    action.scale x * action.scale y = 1 := by
  have t : x⁻¹*y ∈ U := QuotientGroup.eq.mp e
  obtain ⟨i,h⟩ := (rotation_iff (x⁻¹*y)).mp (le t)
  cases x <;> cases y <;> simp [action] at h ⊢

variable (k) in
theorem realize [U.Normal] [IsCyclic U] (dis : U ⊓ W = ⊥) (top : U ⊔ W = rotations n) :
    ∃ a : BraidedAutEquivClass k (Center (Untwisted k (D))),
      a • (canonicalCopy (𝕜 := k) (D)).val = (diagonal kˣ U).subcategory (trivialTwist k (D)) := by
  have le : U ≤ rotations n := top ▸ (show U ≤ U ⊔ W from le_sup_left)
  have dual := dual_scale le
  obtain ⟨χ,inj⟩ := Affine.character k n
  let P : SubgroupDatum (trivialTwist k ((D) × (D)ᵐᵒᵖ)) :=
    ⟨graph (π) (π),Affine.cocycle (π) (π) action action χ,
      Affine.law_cocycle (π) (π) action action χ dual⟩
  refine TwistedGradedVec.TwoFactors.realize k P ?adm U ?_
  · apply Affine.admissible (π) (π) action action χ (QuotientGroup.mk'_surjective U) dual inj
    intro y hy h
    have t : y ∈ U := (QuotientGroup.eq_one_iff y).mp hy
    obtain ⟨i,rfl⟩ := (rotation_iff _).mp (le t)
    rw [detects dis top t (fun j hj => (mul_comm i j).trans
      (h (r j) ((QuotientGroup.eq_one_iff _).mpr hj))),r_zero]
  · intro x
    rw [show P.H = graph (π) (π) from rfl,left_graph]
    exact QuotientGroup.eq_one_iff x

end Dihedral
end CatLib
