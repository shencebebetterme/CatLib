/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:57:06 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.RegularAlgebra
public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.TensorCategory.Tannaka.Equivalence
public import CatLib.Models.FiniteVectorSpaces.Dimension
public import CatLib.Models.FiniteVectorSpaces.Fusion
public import CatLib.FusionCategory.Dimension.RegularHom

/-! # Dimensions of finite group representations

The regular object `kᴳ` represents the forgetful functor by evaluation
at `δ₁`. Counting the multiplicities of simple summands gives
`FPdim Repₖ(G) = ∑_i (dim Vᵢ)² = |G|` in the semisimple case.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u
variable (k G : Type u) [Field k] [Group G] [Finite G]

/-- The left regular object is free on the delta function at `1`. -/
def functionsHomEquiv (X : FDRep k G) : (functions k G ⟶ X) ≃ₗ[k] X := by
  let b : Module.Basis G k (functions k G) := Pi.basisFun k G
  have hb (g : G) : (functions k G).ρ g (b 1) = b g :=
    (leftRegular_basis k G g 1).trans (congrArg b (mul_one g))
  let ev : (functions k G ⟶ X) →ₗ[k] X :=
    { toFun := fun f => f.hom.hom.hom (b 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearEquiv.ofBijective ev (Tannaka.orbit_eval_bijective b (b 1) hb X)

variable [NeZero (Nat.card G : k)] [IsAlgClosed k]

/-- The FP dimension of a representation is its ordinary vector-space dimension. -/
theorem fusionFPDim_eq_finrank (X : FDRep k G) :
    fusionFPDim k X = Module.finrank k X := by
  let F := Action.forget (FGModuleCat k) G
  rw [← fusionFPDim_map k F (fun V W => (Functor.Monoidal.μIso F V W).symm)
    (Functor.Monoidal.εIso F).symm, FiniteVectorSpaces.fusionFPDim_eq_finrank]
  rfl

/-- Over an algebraically closed field with `|G| ≠ 0`, the category
of finite-dimensional `G`-representations has global FP dimension `|G|`. -/
theorem globalFPDim : fusionGlobalFPDim (C := FDRep k G) k = Nat.card G := by
  let := Fintype.ofFinite (SimpleClass (FDRep k G))
  have dim : fusionFPDim k (functions k G) = (Nat.card G : ℝ) := by
    let b : Module.Basis G k (functions k G) := Pi.basisFun k G
    rw [fusionFPDim_eq_finrank, Module.finrank_eq_nat_card_basis b]
  rw [← dim, fusionFPDim_sum_simples]
  rw [fusionGlobalFPDim_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sq, simple_hom_finrank_swap k, (functionsHomEquiv k G i.rep).finrank_eq,
    fusionFPDim_eq_finrank]

end CatLib.FiniteGroupRepresentations
