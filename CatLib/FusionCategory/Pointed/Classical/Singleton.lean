/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:18:44 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.QuaternionOrbit
public import CatLib.FusionCategory.Center.GrassmannianOrder
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # The exceptional supports for groups of order eight -/

@[expose] public section
noncomputable section
namespace CatLib.QuaternionEight
open QuaternionGroup CategoryTheory TwistedGradedVec SubgroupDatum DoubleTriple FusionCenter
open scoped IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
local notation "Q" => QuaternionGroup 2
local notation "z" => (a 2 : QuaternionGroup 2)
local notation "h₀" => trivialTwist k (QuaternionGroup 2)

local notation "A" => BraidedAutEquivClass k (Center (Untwisted k (QuaternionGroup 2)))
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) (QuaternionGroup 2))

theorem singleton (S : ClosedSimpleClasses k (Center (Untwisted k (QuaternionGroup 2))))
    (s : RepCopy S) : S = S₀ := by
  obtain ⟨⟨P,hp⟩,e⟩ := (lagrangianClassification (h₀)
    (trivial_normalized (𝕜 := k) (Q))).surjective ⟨S,s.lagrangian⟩
  have eq : P.subcategory (h₀) = S := congrArg Subtype.val e
  let := P.normalK
  let := hp.abelian
  let := abelian_cyclic P.K
  rw [hp.eq_diagonal] at eq
  have u := diagonal_trivial P.K (k := k) (by rw [eq]; exact s)
  rw [← eq,canonical_diagonal]
  congr 1
  exact DoubleTriple.ext u u rfl

variable (k) in
def parameters :
    (A) ≃* StabilizerParameters (𝕜 := k) (QuaternionGroup 2) := by
  have top : MulAction.stabilizer (A) (S₀) = ⊤ := by
    apply top_unique
    intro b _
    exact singleton _ ((canonicalCopy (𝕜 := k) (Q)).property.smul b)
  exact ((stabilizerEquiv (𝕜 := k) (Q)).trans ((MulEquiv.subgroupCongr top).trans
    Subgroup.topEquiv)).symm

end CatLib.QuaternionEight

namespace CatLib.Dihedral
open CategoryTheory DihedralGroup TwistedGradedVec SubgroupDatum DoubleTriple FusionCenter
open scoped IsMulCommutative
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
local notation "D" => DihedralGroup 4
local notation "z" => (r 2 : DihedralGroup 4)

/-- The central support is excluded in Lemma 9.1. -/
theorem exclude_center (H : Subgroup (DihedralGroup 4)) [H.Normal] [IsMulCommutative H]
    (m : ∀ g, g ∈ H ↔ g=1 ∨ g=z) :
    ¬RepCopy ((diagonal kˣ H).subcategory (trivialTwist k (D))) := by
  intro s
  have sq (g : D) : g*g ∈ H := by
    rw [m]
    cases g with
    | r i | sr i => fin_cases i <;> decide
  have b := GradedVec.Total.sign_bound H s sq (fun a => a=1) rfl (by
    intro a ha d hd
    rcases (m a).mp ha with rfl|rfl <;> rcases (m d).mp hd with rfl|rfl <;> decide)
    (fun g a => map_eq_one_iff _ (MulEquiv.injective _))
    ⟨z,(m _).mpr (.inr rfl),by decide⟩
  let f (x : Bool) : H := if x then ⟨z,(m _).mpr (.inr rfl)⟩ else 1
  have bij : Function.Bijective f := by
    refine ⟨?_,?_⟩
    · intro x y h
      have a := congrArg Subtype.val h
      cases x <;> cases y
      · rfl
      · exact (by decide : (1 : D) ≠ z) a |>.elim
      · exact (by decide : z ≠ (1 : D)) a |>.elim
      · rfl
    · rintro ⟨x,hx⟩
      rcases (m x).mp hx with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
  have c : Nat.card H = 2 := by rw [← Nat.card_congr (Equiv.ofBijective f bij)]; simp
  rw [← c,mul_comm,H.card_mul_index] at b
  let p : {g : D // g*g=1} → D := Subtype.val
  have a := (Nat.bijective_iff_injective_and_card p).mpr
    ⟨Subtype.val_injective,le_antisymm (Nat.card_le_card_of_injective p Subtype.val_injective) b⟩
  obtain ⟨⟨g,h⟩,e⟩ := a.2 (r 1)
  change g = _ at e
  subst g
  exact (by decide : (r 1 : D)*r 1 ≠ 1) h

end CatLib.Dihedral