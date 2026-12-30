/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:04:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeripheralAction

/-! # Scaling of the parabolic cup obstruction under Frobenius

If z is an eigenclass of eigenvalue λ, the cup product with the image
of inverse Frobenius minus qλ has a primitive vanishing on the peripheral
powers. The formula contains both corrections for changing representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B V K : Type} [Group A] [TopologicalSpace A] [T2Space A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [CompactSpace B]
    [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
    {j : B →* A} {ρ : Representation ℂ A V} {D : Set B} {q r : ℕ} {a : A}

namespace InvariantForm

variable (N : NormalInclusion j) (P : InvariantForm ρ)

local notation "α" => pull ρ j
local notation "T" => CoefficientAction.z1 κ (N.coefficients ρ)

def pullForm (P : InvariantForm ρ) (j : B →* A) : InvariantForm (pull ρ j) where
  form := P.form
  invariant b := P.invariant (j b)

local notation "Q" => P.pullForm j

theorem transport_primitive {z y : adicCocycles κ α} {b : B → ℂ}
    (h : (Q).Primitive (T a z) y b) :
    (Q).Primitive z (T a⁻¹ y) (fun g => b (N.action a g)) := by
  intro g t
  dsimp only
  rw [map_mul,h,CoefficientAction.z1_apply,NormalInclusion.coefficients_act,
    ← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,N.inverse_action]
  have k := (N.coefficients ρ).intertwine a g (ρ a⁻¹ (eval (N.action a t) y))
  rw [ρ.self_inv_apply,NormalInclusion.coefficients_act] at k
  change _ + P.form (ρ a (eval g z)) (α (N.action a g) (eval (N.action a t) y)) = _
  rw [← k,P.invariant]
  rfl

private theorem corrected {z w y : adicCocycles κ α} {b : B → ℂ}
    (h : (Q).Primitive (T a z) y b) {l : ℂ} {u v : V}
    (e : ∀ g, eval g (T a z) = l • eval g z + (α g v - v))
    (d : ∀ g, eval g (T a⁻¹ y) = eval g w + ((q : ℂ) * l) • eval g y + (α g u - u)) :
    (Q).Primitive z w (fun g => b (N.action a g) -
      q * (b g + P.form v (eval g y)) - P.form (eval g z) (α g u)) := by
  have r := P.transport_primitive N h
  intro g t
  have x := r g t
  dsimp only at x ⊢
  rw [x,h,d,e,law,law,map_mul]
  change _ - P.form _ (α g * α t <| u) = _
  simp only [End.mul_apply,map_add,map_sub,map_smul,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    show (Q).form = P.form from rfl]
  rw [← show (Q).form = P.form from rfl]
  simp only [(Q).invariant]
  ring

theorem obstruction {z w y : adicCocycles κ α} {b : B → ℂ}
    (h : (Q).Primitive (T a z) y b) {l : ℂ} {u v : V}
    (e : ∀ g, eval g (T a z) = l • eval g z + (α g v - v))
    (d : ∀ g, eval g (T a⁻¹ y) = eval g w + ((q : ℂ) * l) • eval g y + (α g u - u))
    (f : N.Peripheral a D q) (triv : ∀ x ∈ D, α (x ^ r) = 1)
    (hz : KillsPowers D r z) (hy : KillsPowers D r y) :
    ∃ m, (Q).Primitive z w m ∧ ∀ x ∈ D, m (x ^ r) = 0 := by
  refine ⟨_,P.corrected N h e d,fun x hx => ?_⟩
  have k : eval (x^r) (T a z) = 0 := by
    rw [e,hz _ hx,triv _ hx,End.one_apply,sub_self,smul_zero,add_zero]
  obtain ⟨g,hg⟩ := NormalInclusion.Peripheral.powers N f hx r
  have m : b (N.action a (x^r)) = q * b (x^r) := by
    rw [hg,h.conjugate (by rw [map_pow,triv _ hx,one_pow])
      (by rw [eval_pow_fixed _ (triv _ hx),k,smul_zero])
      (by rw [eval_pow_fixed _ (triv _ hx),hy _ hx,smul_zero]),h.pow_right (hy _ hx)]
  dsimp only
  rw [m,hz _ hx,hy _ hx,map_zero,map_zero,LinearMap.zero_apply,add_zero,sub_self,sub_zero]

end InvariantForm

end CatLib.Frobenius.External.Companion
