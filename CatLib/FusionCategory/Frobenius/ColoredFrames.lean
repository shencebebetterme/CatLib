/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:28:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.StableCuts

/-! # Tensor transport for all markings of a colored disk -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Association Disk Sphere ColoredBraid Limits
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

variable {I : Type*} [Fintype I] {F : I → C} {L : Layout F X} {K : Layout F Y}
    {n r i j a b c d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GroupOf r n) V} {f : FreePair} {s : System C κ}
    {g h : GroupOf r n} {t : BraidingTwist C}

variable {w : Fin n → I} (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)
    (x : GroupOn n)
    {τ : Representation ℂ (GroupOf r n) (𝟙_ C ⟶ word F w)}
    (k : Association.discrete τ = σ.comp (Cuts.chartMap r w x))

include act k

theorem marked :
    ∃ e : (𝟙_ C ⟶ word F (w ∘ endpointPerm n x)) ≃ₗ[ℂ] (𝟙_ C ⟶ word F w),
      Marked τ (flat F (w ∘ endpointPerm n x)) e.toLinearMap := by
  let L := flat F (w ∘ endpointPerm n x)
  let : IsIso L.map := inferInstanceAs (IsIso (𝟙 _))
  exact ⟨_,marked_arrange (L := L) x rfl σ act k⟩

theorem framed (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (p : PlaceContinuous κ.toRingHom τ) (z : PentagonWord f) (G : Adjustment s f) :
    ∃ U, Association.Framed τ f U := by
  obtain ⟨e,m⟩ := marked σ act x k
  obtain ⟨u,h⟩ := comb G F (w ∘ endpointPerm n x)
  exact ⟨_,h.framed t ht p z e rfl m⟩
end Cable


end CatLib.Frobenius.Growth
