/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:39:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberExact

/-! # The two arithmetic actions on a geometric fiber

Given compatible exact sequences on the geometric and arithmetic
groups, both actions on the cohomology of the fiber descend to the
arithmetic base. No section is used on the arithmetic group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {M B Q A U V K : Type} [Group M] [Group B] [Group Q] [Group A] [Group U]
  [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace Q]
  [TopologicalSpace A] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [NormedField K] {κ : ℂ →+* K}
  {i : M →* B} {q : B →* Q} {j : B →* A} {k : Q →* U} {p : A →* U}
  {ρ : Representation ℂ A V}

/-- The geometric and arithmetic groups have the same fiber. -/
structure FiberSequence (j : B →* A) (k : Q →* U) (i : M →* B) (q : B →* Q) (p : A →* U) where
  total : NormalInclusion j
  base : NormalInclusion k
  fiber : NormalInclusion (j.comp i)
  geom : FiberGroup i q
  commute : ∀ b, p (j b) = k (q b)
  cont : Continuous p
  onto : Function.Surjective p
  kernel : ∀ a, p a = 1 → ∃ m, j (i m) = a

namespace FiberSequence

variable (S : FiberSequence j k i q p)

include S in
theorem le (ρ : Representation ℂ A V) (h : ∀ m, ρ (j (i m)) = 1) :
    p.ker ≤ ρ.ker := by
  intro a ha
  obtain ⟨m,rfl⟩ := S.kernel a ha
  exact h m

include S in
theorem factored (ρ : Representation ℂ A V) (h : ∀ m, ρ (j (i m)) = 1) :
    ∃ σ : Representation ℂ U V, ∀ a, σ (p a) = ρ a := by
  obtain ⟨r,hr⟩ := S.onto.hasRightInverse
  let v := fun u => ρ (r u)
  have e (a) : v (p a) = ρ a := by
    have m : ρ (r (p a) * a⁻¹) = 1 := S.le ρ h (show r (p a) * a⁻¹ ∈ p.ker by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hr _,mul_inv_cancel])
    have he := congrArg (fun b => b * ρ a) m
    simpa only [← map_mul,inv_mul_cancel_right,one_mul] using he
  let σ : Representation ℂ U V := {
    toFun := v
    map_one' := by simpa only [map_one] using e 1
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := S.onto x
      obtain ⟨b,rfl⟩ := S.onto y
      rw [← map_mul,e,e,e,map_mul] }
  exact ⟨σ,e⟩

def factor (ρ : Representation ℂ A V) (h : ∀ m, ρ (j (i m)) = 1) : Representation ℂ U V :=
  (S.factored ρ h).choose

theorem factor_comp (ρ : Representation ℂ A V) (h : ∀ m, ρ (j (i m)) = 1) (a : A) :
    S.factor ρ h (p a) = ρ a := (S.factored ρ h).choose_spec a

theorem factor_continuous [CompactSpace A] [T2Space U]
    (h : ∀ m, ρ (j (i m)) = 1) (c : PlaceContinuous κ ρ) :
    PlaceContinuous κ (S.factor ρ h) := by
  intro f
  apply (S.cont.isClosedMap.isQuotientMap S.cont S.onto).continuous_iff.mpr
  simp only [Function.comp_def,S.factor_comp]
  exact c f

include S in
theorem compare_action (a : A) (m : M) :
    S.total.action a (i m) = i (S.fiber.action a m) := by
  apply S.total.injective
  exact (S.total.conjugate _ _).trans (S.fiber.conjugate _ _).symm

theorem quotient_action (a : A) (b : B) :
    q (S.total.action a b) = S.base.action (p a) (q b) := by
  apply S.base.injective
  rw [← S.commute,S.total.conjugate,map_mul,map_mul,map_inv,S.commute,S.base.conjugate]

theorem fiber_action (b : B) (m : M) :
    S.fiber.action (j b) m = S.geom.action b m := by
  apply S.fiber.injective
  rw [S.fiber.conjugate,MonoidHom.comp_apply,MonoidHom.comp_apply,S.geom.conjugate,
    map_mul,map_mul,map_inv]

variable [CompactSpace M] [T2Space A] [IsTopologicalGroup A]

local notation "E" => S.fiber.coefficients ρ
local notation "β" => pull ρ (j.comp i)

def directZero (ρ : Representation ℂ A V) : Representation ℂ U (pull ρ (j.comp i)).invariants :=
  S.factor (S.fiber.coefficients ρ).h0 (S.fiber.h0_trivial ρ)

theorem directZero_comp (ρ : Representation ℂ A V) (a : A) :
    S.directZero ρ (p a) = (S.fiber.coefficients ρ).h0 a := S.factor_comp _ _ _

variable (c : PlaceContinuous κ ρ)

def directOne : Representation ℂ U (adicH1 κ β) :=
  S.factor ((E).h1 (κ := κ) (c.comp S.fiber.continuous))
    (fun m => LinearMap.ext (S.fiber.inner_trivial _ m))

theorem directOne_comp (a : A) :
    S.directOne c (p a) = (E).h1 (κ := κ) (c.comp S.fiber.continuous) a := S.factor_comp _ _ _

theorem continuous_zero [CompactSpace A] [T2Space U] [FiniteDimensional ℂ V]
    (d : PlaceContinuous κ ρ) : PlaceContinuous κ (S.directZero ρ) :=
  S.factor_continuous _ ((E).continuous_h0 d)

theorem continuous_one [CompactSpace A] [T2Space U] [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ (adicCocycles κ β)] :
    PlaceContinuous κ (S.directOne c) :=
  S.factor_continuous _ ((E).continuous_h1 c _)

variable [T2Space B] [IsTopologicalGroup B]

theorem pull_zero (ρ : Representation ℂ A V) :
    pull (S.directZero ρ) k = S.geom.base (pull ρ j) := by
  apply MonoidHom.ext
  intro x
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  obtain ⟨b,rfl⟩ := S.geom.surjective x
  change (S.directZero ρ (k (q b)) v).val = _
  rw [← S.commute,S.directZero_comp]
  exact (S.geom.base_apply (pull ρ j) b v).symm

theorem pull_one :
    pull (pull (S.directOne c) k) q = (S.geom.coefficients (pull ρ j)).h1 (κ := κ)
      (by exact c.comp S.fiber.continuous) := by
  apply MonoidHom.ext
  intro b
  change S.directOne c (k (q b)) = _
  rw [← S.commute,S.directOne_comp]
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := adicCocycles.onto v
  rw [CoefficientAction.h1_class]
  refine Eq.trans ?_ ((S.geom.coefficients (pull ρ j)).h1_class
    (κ := κ) (by exact c.comp S.fiber.continuous) b z).symm
  apply congrArg (mkClass κ β)
  apply adicCocycles.ext
  intro m
  change ρ (j b) (eval (S.fiber.action (j b)⁻¹ m) z) =
    ρ (j b) (eval (S.geom.action b⁻¹ m) z)
  rw [← map_inv,S.fiber_action]

end FiberSequence

end CatLib.Frobenius.External.Companion
