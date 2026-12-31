/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:22:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.QuasiRigid.ParabolicResidue

/-! # Transport of the local coboundaries under Frobenius
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module LinearMap adicCocycles
variable {A B V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
  [Group B] [TopologicalSpace B] [CompactSpace B]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {j : B →* A} {ρ : Representation ℂ A V} {D : Set B} {q : ℕ} {a : A} {t : B}
  {l : ℂ}

namespace NormalInclusion

variable (N : NormalInclusion j) (P : InvariantForm ρ)

local notation "β" => pull ρ j
local notation "Q" => P.pullForm j
local notation "Z" => CoefficientAction.z1 κ (N.coefficients ρ)

variable (z : adicCocycles κ (pull ρ j))

theorem transport_local {g : B} {y w : adicCocycles κ ((Q).extension z)} {v : V}
    (change : ∀ u, eval u (Z a z) = eval u (l • z) + (β u v - v))
    (value : eval g w = (ρ a⁻¹ (eval (N.action a g) y).1,
      l * (eval (N.action a g) y).2 - P.form v (eval (N.action a g) y).1))
    (hy : ExactAt y (N.action a g)) : ExactAt w g := by
  obtain ⟨⟨u,r⟩,hu⟩ := hy
  have e := change (N.action a g)
  rw [CoefficientAction.z1_apply,NormalInclusion.coefficients_act,← MulAut.mul_apply,
    ← map_mul,inv_mul_cancel,map_one,map_smul] at e
  change ρ a (eval g z) = _ at e
  have k := (N.coefficients ρ).intertwine a g (ρ a⁻¹ u)
  rw [ρ.self_inv_apply,NormalInclusion.coefficients_act] at k
  refine ⟨(ρ a⁻¹ u,0),?_⟩
  rw [value,hu]
  apply Prod.ext
  · change ρ a⁻¹ (β (N.action a g) u - u) = β g (ρ a⁻¹ u) - ρ a⁻¹ u
    rw [map_sub,← k,ρ.inv_self_apply]
  change l * (r + P.form (eval (N.action a g) z) (β (N.action a g) u) - r) -
      P.form v (β (N.action a g) u - u) =
    0 + P.form (eval g z) (β g (ρ a⁻¹ u)) - 0
  rw [zero_add,sub_zero,← P.invariant a (eval g z),k,e,map_add,map_smul,map_sub,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,map_sub P.form,LinearMap.sub_apply,
    show P.form (β (N.action a g) v) (β (N.action a g) u) = P.form v u from
      P.invariant _ _ _]
  ring

end NormalInclusion

end CatLib.Frobenius.External.Companion
