/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:33:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColoredPairs
public import CatLib.FusionCategory.Frobenius.ContragredientFrames
public import CatLib.FusionCategory.Frobenius.SummandModel

/-! # Preparing the dual of the colored representation at one coefficient place -/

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

open Filter Topology

omit [Fintype I] in
theorem discrete_dual {w : Fin n → I} {σ : Representation ℂ (Colored r w) V}
    {x : GroupOn n} (k : Association.discrete ρ = σ.comp (Cuts.chartMap r w x)) :
    Association.discrete ρ.dual = σ.dual.comp (Cuts.chartMap r w x) := by
  apply MonoidHom.ext
  intro z
  let e := External.Companion.incl (Ordered r n)
  let b := Cuts.chartMap r w x
  change (ρ ((e z)⁻¹)).dualMap = (σ ((b z)⁻¹)).dualMap
  rw [← map_inv e,← map_inv b]
  exact congrArg LinearMap.dualMap (DFunLike.congr_fun k z⁻¹)

variable {w : Fin n → I} (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)

include act in
theorem prepared (hr : 0 < r) (R : RibbonStructure C)
    (ht : R.θ.hom.app (⨁ F) = 𝟙 _) (ss : MixedSplitting C) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ),
      ∀ x, Prepared κ (σ.dual.comp (Cuts.chartMap r w x)) := by
  have := External.stabilizer_fg w
  have : Group.FG (Colored r w) := Group.fg_of_surjective (projection_surjective r (stabilizer w))
  have := ordered_fg r n
  obtain ⟨ℓ,hℓ,j,M,b,u⟩ := adjusted_action σ R
  refine ⟨ℓ,hℓ,j,fun x => ?_⟩
  let l := Cuts.chartMap r w x
  obtain ⟨τ,p,k⟩ := extend_bounded j (σ.comp l) (b.comp l)
  have c : PlaceContinuous j.toRingHom τ := p
  have y : Association.discrete τ = σ.comp l := k
  have q := pairs (s := M) σ act x y c R.toBraidingTwist ht ss hr
  refine ⟨τ.dual,dual_continuous c,discrete_dual y,q.dual,?_⟩
  filter_upwards [u] with f v h
  obtain ⟨G⟩ := v h
  obtain ⟨U,t⟩ := framed σ act x y R.toBraidingTwist ht c h G
  exact t.dual
end Cable


end CatLib.Frobenius.Growth
