/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:36:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RankTwoConfiguration

/-! # Trace-free and full parabolic rigidity agree on colored configurations

The trace of a cocycle for conjugation is additive. Its vanishing on
disk twists forces it to factor through the finite permutation image,
so it is zero. Subtracting a scalar from each local primitive then
places the entire problem in the trace-free representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid ColoredBraid Sphere groupCohomology Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (stabilizer w) V)

private theorem trace_vanish (b : cocycles₁ (Rep.of (ρ.linHom ρ)))
    (hb : ∀ g ∈ twists (stabilizer w), ∃ x, b g = ρ.linHom ρ g x - x)
    (g : stabilizer w) : LinearMap.trace ℂ V (b g) = 0 := by
  let t := LinearMap.trace ℂ V
  have add (x y : stabilizer w) : t (b (x*y)) = t (b y) + t (b x) := by
    rw [(mem_cocycles₁_iff b).mp b.2,map_add]
    exact congrArg (· + t (b x)) (trace_conjugate ρ x (b y))
  let K : Subgroup (stabilizer w) := {
    carrier := {x | t (b x) = 0}
    one_mem' := by change t (b 1) = 0; rw [cocycles₁_map_one,map_zero]
    mul_mem' := by
      intro x y hx hy
      exact (add x y).trans (by rw [show t (b x) = 0 from hx,show t (b y) = 0 from hy,add_zero])
    inv_mem' := by
      intro x hx
      have e := add x x⁻¹
      rw [mul_inv_cancel,cocycles₁_map_one,map_zero,show t (b x) = 0 from hx,add_zero] at e
      exact e.symm }
  let f := (endpointPerm n).comp (stabilizer w).subtype
  have le : f.ker ≤ K := by
    rw [intervalGenerators_kernel,Subgroup.closure_le]
    intro x hx
    obtain ⟨y,e⟩ := hb x (intervalGenerators_twist w hx)
    change t (b x) = 0
    rw [e,map_sub,trace_conjugate,sub_self]
  obtain ⟨m,hm,e⟩ := (isOfFinOrder_of_finite (f g)).exists_pow_eq_one
  have z : t (b (g^m)) = 0 := le (show g^m ∈ f.ker by rw [MonoidHom.mem_ker,map_pow,e])
  have pow (k : ℕ) : t (b (g^k)) = (k : ℂ) * t (b g) := by
    induction k with
    | zero => simp [cocycles₁_map_one]
    | succ k ih => rw [pow_succ',add,ih,Nat.cast_succ,add_mul,one_mul]
  rw [pow] at z
  exact (mul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

variable [FiniteDimensional ℂ V]

theorem parabolic_iff_traceZero :
    Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)) ↔
      Parabolic (twists (stabilizer w)) (Rep.of (traceZero ρ).toRepresentation) := by
  refine ⟨parabolic_traceZero ρ,?_⟩
  intro h b hb
  let c : cocycles₁ (Rep.of (traceZero ρ).toRepresentation) :=
    ⟨fun g => ⟨b g,trace_vanish ρ b hb g⟩,(mem_cocycles₁_iff _).mpr fun x y =>
      Subtype.ext ((mem_cocycles₁_iff b).mp b.2 x y)⟩
  have zero : H1π _ c = 0 := by
    apply h
    intro g hg
    obtain ⟨x,e⟩ := hb g hg
    let d : ℂ := finrank ℂ V
    let a := LinearMap.trace ℂ V x / d
    have mem : x - a • (1 : End ℂ V) ∈ (traceZero ρ).toSubmodule := by
      change LinearMap.trace ℂ V (x - _) = 0
      cases subsingleton_or_nontrivial V with
      | inl h => rw [Subsingleton.elim (x - _) 0, map_zero]
      | inr h =>
        have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := V)).ne'
        rw [map_sub,map_smul,smul_eq_mul,show LinearMap.trace ℂ V 1 = d from LinearMap.trace_one ℂ V,
          div_mul_cancel₀ _ hd,sub_self]
    refine ⟨⟨_,mem⟩,Subtype.ext ?_⟩
    change b g = ρ.linHom ρ g (x - a • 1) - (x - a • 1)
    have one : ρ.linHom ρ g 1 = 1 := by
      change ρ g * (1 * ρ g⁻¹) = 1
      rw [one_mul,← map_mul,mul_inv_cancel,map_one]
    rw [e,map_sub,map_smul,one,sub_sub_sub_cancel_right]
  obtain ⟨y,hy⟩ := (H1π_eq_zero_iff c).mp zero
  exact (H1π_eq_zero_iff b).mpr ⟨y.val,funext fun g => congrArg Subtype.val (congrFun hy g)⟩

end CatLib.Frobenius.External
