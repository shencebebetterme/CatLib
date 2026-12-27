/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:16:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.StableRadical
public import CatLib.TensorCategory.Module.FiniteRelativeDeligne
public import CatLib.TensorCategory.Module.RelativeDeligneTransport

/-! # Projectives in a relative Deligne product

A projective left module is a retract of a free one, and the pair of a
free module with a projective is free on a projective translation.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
attribute [local instance] LeftActionModules.rightAction monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v u w z t
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
    {N : Type z} [Category.{t} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] {P : Type (max t z)} [Category.{t} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{t,max t z} (C := C) (M := M) (N := N) (P := P) k)

open LeftActionModules
open scoped MonoidalLeftAction MonoidalRightAction

/-- A pair of projectives maps to a projective in the balanced product. -/
theorem projective_tensor (m : M) (n : N) [Projective m] [Projective n] :
    Projective (T.tensor.obj.toFunctor.obj (m,n)) := by
  obtain ⟨A, F, hF⟩ := exists_finite_leftAlgebraPresentation (C := C) (M := M) k
  let (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2
  let S := (relativeDeligne (N := N) (A := A.X) k).ofRightEquivalence F
  let e := T.comparison S
  let L := F.toFunctor.obj m
  let : Projective L := F.toFunctor.asEquivalence.toAdjunction.map_projective _ inferInstance
  let π := actionMap A.X L
  let : Epi π := MonadAlgebras.epi_map_freePresentation (F := 𝟭 _) L
  let s : Retract L (regular A.X ⊙ᵣ L.A) :=
    ⟨Projective.factorThru (𝟙 L) π, π, Projective.factorThru_comp _ _⟩
  let O := (exterior A.X (N := N))
  let i : O.obj (regular A.X ⊙ᵣ L.A,n) ≅ (leftActionMonad N A.X).free.obj (L.A ⊙ₗ n) :=
    (balancedExterior A.X).balance (regular A.X) L.A n ≪≫ regularExteriorIso A.X (L.A ⊙ₗ n)
  have t := (leftActionMonad N A.X).adj.map_projective _ (projective_translate L.A n)
  have s₀ : Projective (O.obj (regular A.X ⊙ᵣ L.A,n)) := Projective.of_iso i.symm t
  have s₁ : Projective (O.obj (L,n)) := (s.map (Prod.sectL _ n ⋙ O)).projective (p := s₀)
  exact (e.map_projective_iff _).mp
    (Projective.of_iso ((BalancedBifunctor.forget.mapIso (T.comparisonTensorIso S)).app (m,n)).symm s₁)

end CatLib.RelativeDeligneTensorProduct
