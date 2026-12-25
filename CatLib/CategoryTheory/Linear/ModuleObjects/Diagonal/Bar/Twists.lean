/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:19:03 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Binary
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.GroupLike
public import CatLib.Algebra.Cosimplicial.Normalize


/-! # Multiplicative cocycles, normalized twists and gauge equations
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H

variable (k)

/-- The twist equation in Davydov's order. -/
def TwistEquation
    (x : (H ⊗[k] H)ˣ) : Prop :=
  lastPair k H x.val * lastDelta k H Δ x.val = firstPair k H x.val * firstDelta k H Δ x.val

/-- Both partial counits are units equal to one. -/
def Normalized
    (x : (H ⊗[k] H)ˣ) : Prop :=
  firstEps k H x.val = 1 ∧ lastEps k H x.val = 1

variable (H)

/-- Compare two-tensor units with automorphism cochains. -/
def binaryUnit :
    (T₂)ˣ ≃* (units (algebra k H)).obj ⦋2⦌ := Units.mapEquiv (binary k H).toMulEquiv

variable {k H} (x y : (H ⊗[k] H)ˣ)

theorem binary_cycle :
    Cycle (units (algebra k H)) (binaryUnit k H x) ↔ TwistEquation k x := by
  rw [cycle_two_iff]
  have e (s t : (power k H 3)ˣ) : s = t ↔ s.val = t.val :=
    ⟨congrArg Units.val, Units.ext⟩
  rw [e]
  change (algebra k H).δ 0 (binary k H x.val) * (algebra k H).δ 2 (binary k H x.val) =
    (algebra k H).δ 3 (binary k H x.val) * (algebra k H).δ 1 (binary k H x.val) ↔ _
  rw [binary_zero, binary_two, binary_three, binary_one]
  exact ⟨fun h => (ternary k H).injective ((map_mul (ternary k H) _ _).trans
    (h.trans (map_mul (ternary k H) _ _).symm)), fun h =>
      (map_mul (ternary k H) _ _).symm.trans ((congrArg (ternary k H) h).trans
        (map_mul (ternary k H) _ _))⟩

theorem binary_normal :
    NormalTwo (units (algebra k H)) (binaryUnit k H x) ↔ Normalized k x := by
  have e (s : (power k H 1)ˣ) : s = 1 ↔ s.val = 1 :=
    ⟨congrArg Units.val, fun h => Units.ext h⟩
  rw [NormalTwo, e, e]
  change (algebra k H).σ 0 (binary k H x.val) = 1 ∧
    (algebra k H).σ 1 (binary k H x.val) = 1 ↔ _
  rw [binary_firstEps, binary_lastEps]
  have h (a : H) : unary k H a = 1 ↔ a = 1 := by
    rw [← map_one (unary k H), (unary k H).injective.eq_iff]
  exact and_congr (h _) (h _)

theorem gauge_equation (a : Hˣ) :
    let A := units (algebra k H)
    let c := unaryUnit k H a
    A.δ 0 c * A.δ 2 c * binaryUnit k H x = binaryUnit k H y * A.δ 1 c ↔
      (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val := by
  have e (s t : (power k H 2)ˣ) : s = t ↔ s.val = t.val :=
    ⟨congrArg Units.val, Units.ext⟩
  dsimp only
  rw [e]
  change (algebra k H).δ 0 (unary k H a.val) * (algebra k H).δ 2 (unary k H a.val) *
    (show (algebra k H).obj ⦋2⦌ from binary k H x.val) = (show (algebra k H).obj ⦋2⦌ from binary k H y.val) * (algebra k H).δ 1 (unary k H a.val) ↔ _
  rw [unary_product, unary_one]
  change binary k H _ * binary k H _ = binary k H _ * binary k H _ ↔ _
  rw [← map_mul, ← map_mul, (binary k H).injective.eq_iff]
  rfl

theorem binary_gauge :
    Gauge (units (algebra k H)) (binaryUnit k H x) (binaryUnit k H y) ↔
      ∃ a : Hˣ, (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val := by
  rw [gauge_two_iff, (unaryUnit k H).surjective.exists]
  exact exists_congr (gauge_equation x y)

theorem normal_binary_gauge (hx : Normalized k x) (hy : Normalized k y) :
    Gauge (units (algebra k H)) (binaryUnit k H x) (binaryUnit k H y) ↔
      ∃ a : Hˣ, ε a.val = 1 ∧ (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val := by
  rw [normal_gauge_iff ((binary_normal x).mpr hx) ((binary_normal y).mpr hy),
    (unaryUnit k H).surjective.exists]
  refine exists_congr fun a => and_congr ?_ (gauge_equation x y a)
  exact ⟨fun e => (unary_counit a.val).symm.trans (congrArg Units.val e),
    fun e => Units.ext ((unary_counit a.val).trans e)⟩

end CatLib.ModuleObjects.Diagonal.Bar
