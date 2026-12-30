/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:36:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberBase

/-! # The inflation and restriction sequence in degree one

For a split geometric extension with equivariant projections the sequence
ends in the invariant space of the first cohomology of the fiber. The
proof of exactness in the middle does not require projections.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {M B Q V K : Type} [Group M] [Group B] [Group Q]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {α : Representation ℂ B V}
variable [CompactSpace M] [T2Space B] [IsTopologicalGroup B]

namespace NormalInclusion

variable (N : NormalInclusion i) (c : PlaceContinuous κ α)

local notation "β" => pull α i
local notation "E" => N.coefficients α

/-- Restriction to the fiber at the level of cohomology is invariant
under conjugation by the total group. -/
theorem restriction_fixed (x : adicH1 κ α) :
    (CoefficientMap.restrict α N.continuous).first κ x ∈
      ((E).h1 (κ := κ) (c.comp N.continuous)).invariants := by
  obtain ⟨y,rfl⟩ := onto x
  intro b
  rw [CoefficientMap.first_class,CoefficientAction.h1_class,← sub_eq_zero,
    ← map_sub (mkClass κ β),class_zero]
  refine ⟨eval b y,fun m => ?_⟩
  have eq := law y b (i (N.action b⁻¹ m))
  rw [N.conjugate,inv_inv,mul_assoc b⁻¹,mul_inv_cancel_left,law] at eq
  change α (i m) (eval b y) - eval b y = α b (eval (i (N.action b⁻¹ m)) y) - eval (i m) y
  rw [N.conjugate,inv_inv,mul_assoc b⁻¹]
  exact sub_eq_sub_iff_add_eq_add.mpr eq

def restriction : adicH1 κ α →ₗ[ℂ] ((E).h1 (κ := κ) (c.comp N.continuous)).invariants :=
  ((CoefficientMap.restrict α N.continuous).first κ).codRestrict _ (N.restriction_fixed c)

theorem restriction_class (z : adicCocycles κ α) :
    (N.restriction c (mkClass κ α z)).val =
      mkClass κ β ((CoefficientMap.restrict α N.continuous).cocycle κ z) :=
  CoefficientMap.first_class _ z

omit [CompactSpace M] [T2Space B] [IsTopologicalGroup B] in
include N in
theorem fixed_values (z : adicCocycles κ α) (h : ∀ m, eval (i m) z = 0) (b : B) :
    eval b z ∈ (β).invariants := by
  intro m
  have eq := law z b (i (N.action b⁻¹ m))
  rw [h,map_zero,zero_add,N.conjugate,inv_inv,mul_assoc b⁻¹,mul_inv_cancel_left,
    law,h,add_zero] at eq
  exact eq

end NormalInclusion

namespace FiberGroup

variable (S : FiberGroup i q) (c : PlaceContinuous κ α)

local notation "β" => pull α i

theorem restriction_onto [FiniteDimensional ℂ V] [FiniteDimensional ℂ (adicCocycles κ β)]
    (hP : InvariantProjections α) : Function.Surjective (S.restriction c) := by
  rintro ⟨x,hx⟩
  obtain ⟨z,rfl⟩ := onto x
  obtain ⟨y,hy⟩ := S.extend c hP z hx
  refine ⟨mkClass κ α y,Subtype.ext ?_⟩
  rw [S.restriction_class]
  exact congrArg (mkClass κ β) (adicCocycles.ext hy)

theorem from_base (z : adicCocycles κ α) (h : ∀ m, eval (i m) z = 0) :
    ∃ w : adicCocycles κ (S.base α), (S.inflation α).cocycle κ w = z := by
  let u : Q → (β).invariants := fun b => ⟨_,S.fixed_values z h (S.lift b)⟩
  have a : ∀ x y, u (x*y) = S.base α x (u y) + u x := by
    intro x y
    apply Subtype.ext
    change eval (S.lift (x*y)) z = α (S.lift x) (eval (S.lift y) z) + eval (S.lift x) z
    rw [map_mul,law]
  have d : PlaceContinuous κ u := by
    intro f
    obtain ⟨g,hg⟩ := f.exists_extend
    rw [← hg]
    exact (adicCocycles.continuous z g).comp S.lift_continuous
  refine ⟨⟨⟨u,(groupCohomology.mem_cocycles₁_iff _).mpr a⟩,d⟩,adicCocycles.ext fun b => ?_⟩
  change eval (S.lift (q b)) z = eval b z
  have g := law z (i (S.left b)) (S.lift (q b))
  rw [h,add_zero,show α (i (S.left b)) _ = _ from S.fixed_values z h _ (S.left b),
    S.left_spec,inv_mul_cancel_right] at g
  exact g.symm

theorem exact_first (x : adicH1 κ α) :
    S.restriction c x = 0 ↔ ∃ u, (S.inflation α).first κ u = x := by
  rw [Subtype.ext_iff]
  constructor
  · obtain ⟨z,rfl⟩ := onto x
    rw [S.restriction_class]
    intro hx
    obtain ⟨v,hv⟩ := (class_zero _).mp hx
    have a (m) : eval (i m) (z - delta c v) = 0 := by
      change eval (i m) z - (α (i m) v - v) = 0
      exact sub_eq_zero.mpr (hv m).symm
    obtain ⟨w,hw⟩ := S.from_base _ a
    refine ⟨mkClass κ _ w,?_⟩
    rw [CoefficientMap.first_class,hw,map_sub (mkClass κ α),
      (exact_class c _).mpr ⟨v,rfl⟩,sub_zero]
  rintro ⟨u,rfl⟩
  obtain ⟨w,rfl⟩ := onto u
  rw [CoefficientMap.first_class,S.restriction_class]
  apply (class_zero _).mpr
  refine ⟨0,fun m => ?_⟩
  change _ - (0 : V) = (eval (q (i m)) w).val
  rw [map_zero,sub_zero,S.kill,eval_one]
  rfl

end FiberGroup

end CatLib.Frobenius.External.Companion
