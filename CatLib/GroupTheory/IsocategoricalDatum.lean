/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:16:06 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceKernel
public import CatLib.GroupTheory.SymmetricMultiplier
public import CatLib.GroupTheory.CharacterCount
public import CatLib.GroupTheory.RootableUnits
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Invariant symplectic data for isocategorical groups

Etingof–Gelaki, *Isocategorical groups*, equations (1)–(2). The tensor
comparison here is j = J⁻¹. For a character χ of the normal abelian
subgroup the scalar u(g,χ) is z(g)(gχ)⁻¹ in the paper's convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]

/-- An invariant perfect alternating pairing on the dual of a normal
abelian subgroup. At first we allow arbitrary finite order. -/
structure Datum (G : Type) [Group G] where
  A : Subgroup G
  [normal : A.Normal]
  [comm : IsMulCommutative A]
  R : (A →* ℂˣ) ≃* A
  diag (χ : A →* ℂˣ) : χ (R χ) = 1
  invariant (x : G) (a c : A) :
    R.symm (MulAut.conjNormal x a) (MulAut.conjNormal x c) = R.symm a c

attribute [instance] Datum.normal Datum.comm

namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A

instance : CommGroup D.A := { (inferInstance : Group D.A) with mul_comm := mul_comm' }

/-- Conjugation factors through the quotient because A is abelian. -/
def action : (K) →* MulAut D.A :=
  QuotientGroup.lift D.A MulAut.conjNormal (by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    ext a
    change x * a.val * x⁻¹ = a.val
    have e := congrArg Subtype.val (mul_comm (⟨x,hx⟩ : D.A) a)
    change x * a.val = a.val * x at e
    rw [e,mul_inv_cancel_right])

def act : (K) →* MulAut (W) where
  toFun x := (D.R.trans (D.action x)).trans D.R.symm
  map_one' := by ext χ; simp
  map_mul' x y := by ext χ; simp

theorem act_apply (x : K) (χ : W) (a : D.A) :
    D.act x χ (D.action x a) = χ a := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change D.R.symm (MulAut.conjNormal x (D.R χ)) (MulAut.conjNormal x a) = _
    rw [D.invariant, MulEquiv.symm_apply_apply]

theorem act_R (x : K) (χ : W) : D.R (D.act x χ) = D.action x (D.R χ) :=
  D.R.apply_symm_apply _

theorem act_fixed (x : K) (χ ψ : W) :
    D.act x ψ (D.R (D.act x χ)) = ψ (D.R χ) := by rw [act_R,act_apply]

structure System where
  j : (D.A →* ℂˣ) →* (D.A →* ℂˣ) →* ℂˣ
  skew (χ ψ) : ψ (D.R χ) = j ψ χ / j χ ψ
  u : (G ⧸ D.A) → (D.A →* ℂˣ) → ℂˣ
  unit (χ) : u 1 χ = 1
  law (x χ ψ) : u x (χ*ψ) / (u x χ * u x ψ) = j (D.act x χ) (D.act x ψ) / j χ ψ

/-- Prescribe the bicharacter before solving the gauge equations. -/
theorem exists_system_with [Finite G] (j : (W) →* (W) →* ℂˣ)
    (hj : ∀ χ ψ : W, ψ (D.R χ) = j ψ χ / j χ ψ) :
    ∃ S : D.System, S.j = j := by
  let := rootableByUnitsOfIsAlgClosed ℂ
  have hu (x : K) : ∃ u : (W) → ℂˣ, (x = 1 → ∀ χ, u χ = 1) ∧
      ∀ χ ψ, u (χ*ψ) / (u χ * u ψ) = j (D.act x χ) (D.act x ψ) / j χ ψ := by
    by_cases hx : x = 1
    · subst x
      exact ⟨1,by simp,by simp⟩
    let l (χ ψ : W) := j (D.act x χ) (D.act x ψ) / j χ ψ
    have sym (χ ψ) : l χ ψ = l ψ χ := by
      have h := D.act_fixed x χ ψ
      rw [hj,hj] at h
      unfold l
      rw [div_eq_div_iff_mul_eq_mul] at h ⊢
      exact (mul_comm _ _).trans h.symm
    obtain ⟨u,t⟩ := AbelianThreeCocycle.exists_gauge_of_symmetric l (by
      intro χ ψ ρ
      simp only [l,map_mul, MonoidHom.mul_apply]
      rw [div_mul_div_comm, div_mul_div_comm]
      simp only [mul_comm, mul_left_comm]) sym
    exact ⟨u,fun h => (hx h).elim,fun χ ψ => (t χ ψ).symm⟩
  choose u h eq using hu
  exact ⟨⟨j,hj,u,h 1 rfl,eq⟩,rfl⟩

theorem exists_system [Finite G] : Nonempty D.System := by
  let := rootableByUnitsOfIsAlgClosed ℂ
  let e : (W) →* (W) →* ℂˣ :=
    MonoidHom.mk' (fun χ => MonoidHom.mk' (fun ψ : W => ψ (D.R χ)) (by intros; rfl))
      (fun χ ψ => MonoidHom.ext fun ρ => by simp)
  obtain ⟨j,hj⟩ := AbelianThreeCocycle.alternating_commutator e D.diag
  change ∀ χ ψ : W, ψ (D.R χ) = j ψ χ / j χ ψ at hj
  obtain ⟨S,_⟩ := D.exists_system_with j hj
  exact ⟨S⟩

namespace System
variable {D} (S : D.System)

@[simp] theorem u_one (x : K) : S.u x 1 = 1 := by
  have h := S.law x 1 1
  have e : (1 : W) * 1 = 1 := by ext; simp
  have i : D.act x (1 : W) = 1 := by
    apply D.R.injective
    rw [D.act_R,map_one,map_one]
  rw [e, i, div_self', div_eq_one] at h
  exact (mul_left_cancel (a := S.u x 1) (h.symm.trans (mul_one _).symm))

end System
end Datum
end CatLib.Isocategorical
