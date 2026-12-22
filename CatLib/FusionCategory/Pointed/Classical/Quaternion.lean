/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:25:14 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.Singleton
public import CatLib.GroupTheory.OrderEight.Multiplier
public import CatLib.GroupTheory.OrderEight.QuaternionOuter

/-! # The Brauer–Picard group of quaternion-graded vector spaces -/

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

variable (k)

/-- Nikshych–Riepel (41), over every algebraically closed field of characteristic zero. -/
def symmetric :
    BraidedAutEquivClass k (Center (Untwisted k (QuaternionGroup 2))) ≃* Equiv.Perm (Fin 3) := by
  let := rootableByUnitsOfIsAlgClosed k
  have van : Subsingleton (ScalarH2 (Q) kˣ) := ScalarCocycle.quaternion
  let i : OuterAut (Q) →* StabilizerParameters (𝕜 := k) (Q) := SemidirectProduct.inr
  have sur : Function.Surjective i := by
    rintro ⟨c,o⟩
    rw [van.allEq c 1]
    exact ⟨o,rfl⟩
  let e := MulEquiv.ofBijective i ⟨SemidirectProduct.inr_injective,sur⟩
  exact ((parameters k).trans e.symm).trans outerEquiv

end CatLib.QuaternionEight