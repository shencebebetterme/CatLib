/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:22:52 +08:00
-/
module

public import CatLib.FusionCategory.Center.LagrangianRank
public import CatLib.FusionCategory.LagrangianTransport

/-! # The center of the category of modules over a connected étale algebra

For a braided fusion category `C`, write `A⁺` for the positive central lift of `A`.
The descent of a local `A⁺`-module to a central `A`-module is fully faithful by
testing on free modules. The source and target both have dimension
`(FPdim(C) / FPdim(A)) ^ 2` because `Z(C)` is nondegenerate, even if `C` is degenerate.

See Schauenburg, *The monoidal center construction and bimodules*, Corollary 4.5,
and Davydov–Müger–Nikshych–Ostrik, *The Witt group of non-degenerate braided fusion
categories*, Theorem 3.20.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralCondensation
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A]

/-- The positive lift `A⁺ = (A, β_ A -)` preserves connectedness and the bimodule
splitting of multiplication. -/
theorem centralAlgebra_connectedEtale (h : IsConnectedEtaleAlgebraObject k A) :
    IsConnectedEtaleAlgebraObject k (centralAlgebra A).X := by
  let : (Center.ofBraided C).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  exact h.map (Center.ofBraided C) centerOfBraidedFullyFaithful

section
variable [IsCommMonObj A] [LeftRigidCategory (RightModules A)]

/-- Central descent acts by `f ↦ f` on carriers and preserves sums. -/
instance toCenterAdditive : (toCenter A).Additive where
  map_add := by intros; exact Center.ext _ _ (Monad.Algebra.Hom.ext rfl)

/-- Central descent preserves scalar multiples, `F.map (a • f) = a • F.map f`. -/
instance toCenterLinear : (toCenter A).Linear k where
  map_smul := by intros; exact Center.ext _ _ (Monad.Algebra.Hom.ext rfl)

end

variable [IsAlgClosed k] [CharZero k] (h : IsConnectedEtaleAlgebraObject k A)

/-- Central descent gives `Z(C)⁰_{A⁺} ≃ᵇʳ Z(C_A)`. The half-braiding on an
`A`-module `N` descends from the original half-braiding on its carrier. -/
def localCenterEquivalence :
    letI := h.1.1
    letI := RightModules.rigid k A h.1.2
    LinearBraidedEquivalence k (LocalModules (centralAlgebra A).X) (Center (RightModules A)) := by
  letI := h.1.1
  letI := RightModules.rigid k A h.1.2
  letI := RightModules.fusion k A h
  letI := FusionCategory.center k C
  letI := FusionCategory.center k (RightModules A)
  let et := centralAlgebra_connectedEtale k A h
  letI := LocalModules.braidedFusion k (centralAlgebra A).X et
  letI := (LocalModules.braidedFusion k (centralAlgebra A).X et).rigid
  have equiv : (toCenter A).IsEquivalence := by
    apply FusionImage.isEquivalence_of_globalFPDim k _ (fullyFaithful A)
    rw [LocalModules.globalFPDim k _ et (isMugerNondegenerate_center k), globalFPDim_center,
      globalFPDim_center, RightModules.globalFPDim k A h, div_pow]
    have dim : fusionFPDim k (centralAlgebra A).X = fusionFPDim k A := by
      let : (Center.ofBraided C).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
      exact fusionFPDim_map k (Center.ofBraided C) (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
        (Functor.Monoidal.εIso _).symm A
    rw [dim]
  exact { equiv := (toCenter A).asEquivalence
          braided := toCenterBraided A
          additive := toCenterAdditive k A
          linear := toCenterLinear k A }

end CatLib.CentralCondensation
