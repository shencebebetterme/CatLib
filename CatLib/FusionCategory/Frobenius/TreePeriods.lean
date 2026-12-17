/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:44:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeSlices
public import CatLib.FusionCategory.Frobenius.HighInterval

/-! # From a period on the Hochschild complex to global rigidity

The periods are on the disk quotients. A four-point class may be
represented on a smaller space, included equivariantly into the full
fiber, and the chosen representatives may differ by a coboundary.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open groupCohomology CategoryTheory MonoidalCategory MonObj Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {G H : Type} [Group G] [Group H] {A : Rep.{0} ℂ G}

theorem along_of_interval {C : Type*} [Category* C] [MonoidalCategory C]
    (B : C) [MonObj B] [Preadditive C] [Linear ℂ C]
    (δ : B ⊗ B ⟶ B ⊗ B) (ξ : ChainsThree B →ₗ[ℂ] ℂ)
    (closed : IntervalTrivial B δ ξ) (b : cocycles₁ A) (f : H →* G)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ H V) (embed : V →ₗ[ℂ] ChainsThree B)
    (g₀ g₁ : H) (frames : Set H)
    (gen : Subgroup.closure (insert g₀ (insert g₁ frames)) = ⊤)
    (h₀ : ∀ x, embed (ρ g₀ x) = embed x ≫ twistZero B δ)
    (h₁ : ∀ x, embed (ρ g₁ x) = embed x ≫ twistOne B δ)
    (c : cocycles₁ (Rep.of ρ.dual)) (triv : frames ⊆ TwistQuotient.kernel c)
    (c₀ : c g₀ = 0) (c₁ : c g₁ = (ξ.comp embed) - ρ.dual g₁ (ξ.comp embed))
    (i : Module.Dual ℂ V →ₗ[ℂ] A) (hi : ∀ g v, i (ρ.dual g v) = A.ρ (f g) (i v))
    (y : A) (hy : ∀ g, b (f g) = i (c g) + (A.ρ (f g) y - y)) :
    TrivialAlong b f := by
  have hv := closed ρ embed g₀ g₁ frames gen h₀ h₁ c triv c₀ c₁
  obtain ⟨x,hx⟩ := (H1π_eq_zero_iff c).mp hv
  refine ⟨i x + y,fun g => ?_⟩
  have e : ρ.dual g x - x = c g := congrFun hx g
  rw [hy,← e,map_sub,hi,map_add]
  abel

variable {Γ : ℕ → Type} [∀ m, Group (Γ m)] {n : ℕ}
    (D : Clutching Γ) (base : Γ n →* G)

section Interval

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    [Preadditive C] [Linear ℂ C] (δ : B ⊗ B ⟶ B ⊗ B)

/-- The two local inertia formulas on a disk quotient and its map to
the pulled-back system. No fixed point is part of this data. -/
def Coordinates (ξ : ChainsThree B →ₗ[ℂ] ℂ) (b : cocycles₁ A) (f : H →* G) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (ρ : Representation ℂ H V) (embed : V →ₗ[ℂ] ChainsThree B)
    (g₀ g₁ : H) (frames : Set H),
    Subgroup.closure (insert g₀ (insert g₁ frames)) = ⊤ ∧
    (∀ x, embed (ρ g₀ x) = embed x ≫ twistZero B δ) ∧
    (∀ x, embed (ρ g₁ x) = embed x ≫ twistOne B δ) ∧
    ∃ c : cocycles₁ (Rep.of ρ.dual), frames ⊆ TwistQuotient.kernel c ∧
      c g₀ = 0 ∧ c g₁ = (ξ.comp embed) - ρ.dual g₁ (ξ.comp embed) ∧
    ∃ i : Module.Dual ℂ V →ₗ[ℂ] A, (∀ g v, i (ρ.dual g v) = A.ρ (f g) (i v)) ∧
    ∃ y : A, ∀ g, b (f g) = i (c g) + (A.ρ (f g) y - y)

theorem class_zero [Finite (Γ 3)] [Finite H] (hn : 3 ≤ n)
    (q : G →* H) (cover : q.ker ≤ base.range)
    (d : Detects D base A) (b : cocycles₁ A)
    (ξ : ChainsThree B →ₗ[ℂ] ℂ) (closed : IntervalTrivial B δ ξ)
    (localData : ∀ f : Γ 4 →* G, Slice D base f → Coordinates B δ ξ b f) :
    H1π A b = 0 := by
  apply colored D base hn q cover d b
  intro f hf
  obtain ⟨V,add,mod,ρ,embed,g₀,g₁,frames,gen,h₀,h₁,c,triv,c₀,c₁,i,hi,y,hy⟩ := localData f hf
  exact along_of_interval B δ ξ closed b f ρ embed g₀ g₁ frames gen h₀ h₁ c triv c₀ c₁ i hi y hy

end Interval

end CatLib.Frobenius.Boundary
