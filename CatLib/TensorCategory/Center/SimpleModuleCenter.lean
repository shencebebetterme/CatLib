/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:48:02 +08:00
-/
module

public import CatLib.TensorCategory.Center.FullCenterEmbedding
public import CatLib.TensorCategory.Center.OppositeInduction
public import CatLib.TensorCategory.Module.SimpleAlgebraDual
public import CatLib.TensorCategory.Module.ExactCenterMorita
public import CatLib.TensorCategory.Center.DimensionModule
public import CatLib.TensorCategory.Module.BlockMoritaDualTensor

/-! # The full center of a simple quotient and the canonical algebra

For a simple algebra Δ let M be its right modules and D the dual of C
at M. The action gives a braided equivalence to the center of the tensor
reverse of D. Under this equivalence the full center of Δ becomes the
canonical algebra. This realizes the target of the embedding used in
Ostrik–Utiralova, Theorem 5.13.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Reverse the tensor order of the dual to compensate for the reversal
of the braiding by the central action (7.50). -/
def moduleCenterEquivalence (k : Type*) [Field k] {C M : Type*}
    [Category* C] [FiniteMultitensorCategory k C] [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k] (hf : IsFaithfulModuleCategory C M) :
    LinearBraidedEquivalence k (Center C) (Center (DualModuleCategory C M k)ᴹᵒᵖ) := by
  let F := centerAction C M k
  let G := CenterOpposite.functor (DualModuleCategory C M k)
  let : F.IsEquivalence := centerActionIsEquivalenceOfFaithful k hf
  letI := reverseBraiding (Center (DualModuleCategory C M k))
  letI : F.Braided := centerActionBraided k C M
  letI : G.Braided := CenterOpposite.braided
  letI : G.Additive := { map_add := by intros; rfl }
  letI : G.Linear k := { map_smul := by intros; rfl }
  exact { equiv := (F ⋙ G).asEquivalence
          braided := inferInstanceAs (F ⋙ G).Braided
          additive := inferInstanceAs (F ⋙ G).Additive
          linear := inferInstanceAs ((F ⋙ G).Linear k) }

section SimpleAlgebra
universe u v
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    (A : Mon C) [Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A))]

local notation "R" => RightModules A.X
local notation "Q" => DualModuleCategory C (RightModules A.X) k

/-- A nonzero regular module witnesses faithfulness. -/
theorem faithful_modules (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    (A : Mon C) (nz : ¬ IsZero A.X) : IsFaithfulModuleCategory C (RightModules A.X) := by
  let := Bimodule.linearModuleCategory k A
  have : Simple (𝟙_ C) := RingCategory.simpleUnit k
  have nr : ¬ IsZero (RightModules.regular A.X) :=
    fun h => nz ((rightModuleMonad A.X).forget.map_isZero h)
  intro U _ _
  exact ⟨RightModules.regular A.X, fun h => Simple.not_isZero U
    (actionRight_detects_zero (C := C) _ nr U h)⟩

/-- The dual with reversed tensor order is Morita equivalent to C by construction. -/
theorem morita_reverse_dual :
    letI := Bimodule.finiteTensorOfSimple k A
    letI := FiniteTensorCategory.reverseTensor k (DualModuleCategory C R k)
    AreCategoricallyMoritaEquivalent.{max u v,v} k C (Q)ᴹᵒᵖ := by
  let := Bimodule.linearModuleCategory k A
  let := Bimodule.finiteTensorOfSimple k A
  let := FiniteTensorCategory.reverseTensor k (DualModuleCategory C R k)
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Bimodule.exact_of_simple k A, ⟨{ equiv := mopMopEquivalence (Q), linear := by intros; rfl }⟩⟩

end SimpleAlgebra
end CatLib.CentralEnd
