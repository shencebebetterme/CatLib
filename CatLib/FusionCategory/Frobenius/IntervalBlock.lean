/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:42:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalCocycle
public import CatLib.FusionCategory.Frobenius.BarPeriod

/-! # Four-point vanishing from the two pairs of bar faces

Realize a four-point block in the invariant chains. The interval
period is evaluated in the contragredient representation. If the
two sums of faces are fixed by their respective inertia elements,
the endpoint formula kills the class.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Preadditive C] {k : Type} [Field k] [Linear k C] (p : Rotation k C)
local notation "Q" => (𝟙_ C ⟶ (B ⊗ B) ⊗ B)

/-- Endpoint 0 joins the two middle letters or the two across the cut. -/
def atZero : ChainsThree B →ₗ[k] Q :=
  Linear.rightComp k (𝟙_ C) (right B B ▷ B) +
    Rotation.cyclic B p (extend B (extend B μ[B]))

/-- Endpoint 1 joins the first or the last two letters. -/
def atOne (k : Type) [Field k] [Linear k C] : ChainsThree B →ₗ[k] Q :=
  Linear.rightComp k (𝟙_ C) (μ[B] ▷ B ▷ B) +
    Linear.rightComp k (𝟙_ C) (right B (B ⊗ B))

variable {G V : Type} [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (ι : V →ₗ[k] ChainsThree B)
local notation "A" => Rep.of ρ.dual

theorem interval_vanishing (g₀ g₁ : G) (frames : Set G)
    (gen : Subgroup.closure (Insert.insert g₀ (Insert.insert g₁ frames)) = ⊤)
    (h₀ : ∀ x, atZero B p (ι (ρ g₀ x)) = atZero B p (ι x))
    (h₁ : ∀ x, atOne B k (ι (ρ g₁ x)) = atOne B k (ι x))
    (ξ : ChainsThree B →ₗ[k] k) (φ : Q →ₗ[k] k)
    (he : ∀ f : ChainsThree B,
      ξ f = (φ (f ≫ μ[B] ▷ B ▷ B) + φ (f ≫ right B (B ⊗ B))) -
        (φ (f ≫ right B B ▷ B) + φ (p.rot ((B ⊗ B) ⊗ B) B f ≫ extend B (extend B μ[B]))))
    (b : cocycles₁ A) (triv : frames ⊆ TwistQuotient.kernel b)
    (b₀ : b g₀ = 0) (b₁ : b g₁ = (ξ.comp ι) - ρ.dual g₁ (ξ.comp ι)) :
    H1π A b = 0 := by
  let P₀ := (φ.comp (atZero B p)).comp ι
  let P₁ := (φ.comp (atOne B k)).comp ι
  have fixed (g : G) (t : ChainsThree B →ₗ[k] Q)
      (ht : ∀ x, t (ι (ρ g x)) = t (ι x)) :
      ρ.dual g ((φ.comp t).comp ι) = (φ.comp t).comp ι := by
    ext x
    have h := ht (ρ g⁻¹ x)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
    exact congrArg φ h.symm
  refine TwistQuotient.interval_class_zero b g₀ g₁ frames gen triv P₀ P₁ (ξ.comp ι)
    ?_ (fixed _ _ h₀) (fixed _ _ h₁) b₀ b₁
  change ξ.comp ι = P₁ - P₀
  ext x
  simp only [P₁, P₀, LinearMap.comp_apply, LinearMap.sub_apply, atOne, atZero,
    LinearMap.add_apply, map_add]
  exact he (ι x)

end CatLib.Frobenius.Hochschild
