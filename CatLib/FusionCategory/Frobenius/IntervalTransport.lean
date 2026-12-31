/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:37:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedWeights
public import CatLib.FusionCategory.Frobenius.WeightTransfer

/-! # Linear changes of frame for the ordered group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Spectrum Pencil
variable {n a b c d e i j r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
  {D : Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
  {ρ : Representation ℂ (GroupOf r n) V}

/-- Compare an action with its pullback on intervals alone. -/
structure Framed (ρ : Representation ℂ (GroupOf r n) V) (f : FreePair) (U : End ℂ V) : Prop where
  unit : IsUnit U
  fixes : ∀ i j, i ≤ j → j ≤ n →
    Commute (ρ ((ordered r n).t i j)) (ρ (split (ordered r n) f 0 i j) * U)

/-- Complete reducibility is tested only on three consecutive blocks. -/
def Pairs (ρ : Representation ℂ (GroupOf r n) V) : Prop :=
  ∀ ⦃a b c d : ℕ⦄, a < b → b < c → c < d → d ≤ n →
    (pair ρ ((ordered r n).t a c) ((ordered r n).t b d)).IsSemisimpleRepresentation

theorem Framed.at_frame (h : Framed ρ f U) {g : GroupOf r n} (ij : i ≤ j) (jn : j ≤ n)
    (e : Fixes (ordered r n) f i j g) :
    Commute (ρ ((ordered r n).t i j)) (ρ g * U) :=
  e.linear ρ (h.fixes i j ij jn)

theorem Framed.on_generator (h : Framed ρ f U) (t : Testing κ p r n D f σ)
    (ij : i ≤ j) (jn : j ≤ n) :
    U * ρ ((ordered r n).t i j) = ρ (σ ((ordered r n).t i j)) * U := by
  apply ((Group.isUnit (split (ordered r n) f 0 i j)).map ρ).mul_right_inj.mp
  rw [← mul_assoc,← mul_assoc,← (h.fixes i j ij jn).eq,
    ← mul_assoc,← map_mul,← t.moves i j ij jn,map_mul]

theorem framed_of_transport (t : Testing κ p r n D f σ) (u : IsUnit U)
    (e : ∀ g, U * ρ g = ρ (σ g) * U) : Framed ρ f U := by
  refine ⟨u,fun i j ij jn => ?_⟩
  unfold Commute SemiconjBy
  rw [mul_assoc,e,← mul_assoc,← map_mul,← t.moves i j ij jn,map_mul,mul_assoc]

variable [FiniteDimensional ℂ V]

theorem Framed.transport (h : Framed ρ f U) (t : Testing κ p r n D f σ)
    (l : PlaceContinuous κ.toRingHom ρ) (g : GroupOf r n) : U * ρ g = ρ (σ g) * U := by
  let S : Subgroup (GroupOf r n) := {
    carrier := {g | U * ρ g = ρ (σ g) * U}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change U * ρ x = _ at hx
      change U * ρ y = _ at hy
      rw [mem_ofPred_eq,map_mul,map_mul,map_mul,← mul_assoc,hx,mul_assoc,hy,mul_assoc]
    inv_mem' := by
      intro x hx
      change U * ρ x = _ at hx
      apply ((Group.isUnit (σ x)).map ρ).mul_right_inj.mp
      rw [← mul_assoc,← mul_assoc,← hx,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one,
        ← map_mul,← map_mul,mul_inv_cancel,map_one,map_one,one_mul] }
  exact on_intervals S ((PlaceContinuous.const U |>.mul l).closed_equal
    ((l.comp σ.continuous).mul (.const _))) (fun _ _ => h.on_generator t) g

end Association

end CatLib.Frobenius.Growth
