/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:50:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ConjugatePower

/-! # Peripheral orders of periodic systems

Conjugacy to an expanding power forces finite order on the three inertia
generators. On a simple factor the intertwiner can have determinant one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module
variable {G H K V W D : Type} [Group G] [Group H] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype D] [DecidableEq D] {L : MRep G D K}
    {ρ : Representation K G V} {τ : Representation K G W} {j : H →* G}
open Binary
variable {ℓ q : ℕ} {α : G →* G} {σ : Words →* G} {U : Matrix D D K}

def Raises (α : G →* G) (q : ℕ) (x : G) : Prop :=
  ∃ h : G, α x = h * x^q * h⁻¹

def CuspPowers (σ : Words →* G) (α : G →* G) : Prop :=
  ∃ q : ℕ, 1 < q ∧ Raises α q (σ (FreeGroup.of 0)) ∧ Raises α q (σ (FreeGroup.of 1)) ∧
    Raises α q (σ (FreeGroup.of 0 * FreeGroup.of 1))

theorem Coefficients.order (a : Coefficients L ρ) {x : G} (e : IsOfFinOrder (L x)) :
    IsOfFinOrder (ρ x) := by
  obtain ⟨n,p,t⟩ := isOfFinOrder_iff_pow_eq_one.mp e
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,a.pow t⟩

theorem Coefficients.peripheral (a : Coefficients L ρ) (e : Binary.peripheral (L.comp σ)) :
    Binary.peripheral (ρ.comp σ) :=
  ⟨a.order (x := σ _) e.1,a.order (x := σ _) e.2.1,a.order (x := σ _) e.2.2⟩

variable [IsAlgClosed K] [Fact ℓ.Prime] [CharP K ℓ]

include ℓ in
theorem Raises.order {x : G} (e : Raises α q x)
    (b : 1 < q) (u : Intertwines (L.comp α) L U) : IsOfFinOrder (L x) := by
  obtain ⟨h,t⟩ := e
  apply conjugate_power (ℓ := ℓ) ((Group.isUnit x).map L)
    (((Group.isUnit h⁻¹).map L).mul u.unit) b
  rw [mul_assoc,u.commutes,MonoidHom.comp_apply,← mul_assoc,← map_mul L,t,
    mul_assoc h,inv_mul_cancel_left,map_mul,map_pow,mul_assoc]

include ℓ in
theorem CuspPowers.peripheral (e : CuspPowers σ α) (u : Intertwines (L.comp α) L U) :
    Binary.peripheral (L.comp σ) := by
  obtain ⟨_,p,x,y,z⟩ := e
  exact ⟨x.order (ℓ := ℓ) p u,y.order (ℓ := ℓ) p u,z.order (ℓ := ℓ) p u⟩

omit [Fact ℓ.Prime] [CharP K ℓ] in
theorem normalize_det [FiniteDimensional K V] (n : 0 < finrank K V)
    {T : End K V} (w : IsUnit T) (e : ∀ g, T * ρ g = ρ (α g) * T) :
    ∃ S : End K V, IsUnit S ∧ LinearMap.det S = 1 ∧ ∀ g, S * ρ g = ρ (α g) * S := by
  have a := (w.map LinearMap.det).ne_zero
  obtain ⟨z,b⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det T)⁻¹ n
  have nz : z ≠ 0 := fun h => inv_ne_zero a (b.symm.trans (by rw [h,zero_pow n.ne']))
  exact ⟨z • T,IsUnit.smul (Units.mk0 z nz) w,by rw [LinearMap.det_smul,b,inv_mul_cancel₀ a],
    fun g => by rw [smul_mul_assoc,e,mul_smul_comm]⟩

end CatLib.Frobenius.Deformation
