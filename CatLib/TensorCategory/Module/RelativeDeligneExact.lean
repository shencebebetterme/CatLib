/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:30:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteRelativeDeligne
public import CatLib.TensorCategory.Module.RelativeDeligneTransport

/-! # Exactness in each variable of the balanced exterior product

In a model by left actions the two slices become ordinary action functors
after forgetting `A`. A comparison equivalence transports exactness to any
other realization. See Douglas, Schommer-Pries and Snyder, *The balanced
tensor product of module categories*, Theorem 3.3 (3).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open scoped MonoidalLeftAction CategoryTheory.Prod
attribute [local instance] LeftActionModules.rightAction MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
universe v u w z t

namespace LeftActionModules
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
  [MonoidalLeftAction C N] (A : C) [MonObj A]

/-- In the algebra model, varying the left module gives
`U(L ⊠ n) ≅ U(L) ⊙ₗ n`, so a left exact action gives a left exact slice. -/
theorem exterior_leftExact_first (n : N) [PreservesFiniteLimits (actionRight C n)] :
    PreservesFiniteLimits ((balancedExterior A).first n) := by
  let U := (leftActionMonad C A).forget
  let V := (leftActionMonad N A).forget
  let K := (balancedExterior A).first n
  let e : U ⋙ actionRight C n ≅ K ⋙ V := NatIso.ofComponents (fun L => Iso.refl (L.A ⊙ₗ n)) (by
    intro L L' f
    change (f.f ⊵ₗ n) ≫ 𝟙 _ = 𝟙 _ ≫ ((exterior A).map (f ×ₘ 𝟙 n)).f
    rw [exterior_map, actionHom_id, Category.comp_id, Category.id_comp])
  let : PreservesFiniteLimits (K ⋙ V) := preservesFiniteLimits_of_natIso e
  exact preservesFiniteLimits_of_reflects_of_preserves K V

/-- In the other slice, the underlying action is `n ↦ U(L) ⊙ₗ n`. -/
theorem exterior_leftExact_second (L : LeftActionModules C A)
    [PreservesFiniteLimits (actionLeft N L.A)] :
    PreservesFiniteLimits ((balancedExterior (N := N) A).second L) := by
  let V := (leftActionMonad N A).forget
  let K := (balancedExterior (N := N) A).second L
  let e : actionLeft N L.A ≅ K ⋙ V := NatIso.ofComponents (fun n => Iso.refl (L.A ⊙ₗ n)) (by
    intro n n' f
    change L.A ⊴ₗ f ≫ 𝟙 _ = 𝟙 _ ≫ ((exterior A).map (𝟙 L ×ₘ f)).f
    rw [exterior_map, Category.comp_id, Category.id_comp]
    exact (id_actionHom L.A f).symm)
  let : PreservesFiniteLimits (K ⋙ V) := preservesFiniteLimits_of_natIso e
  exact preservesFiniteLimits_of_reflects_of_preserves K V

end LeftActionModules

namespace RelativeDeligneTensorProduct
variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalRightAction C M] [LinearModuleCategory Cᴹᵒᵖ M k]
  {N : Type z} [Category.{t} N] [Abelian N] [Linear k N]
  [MonoidalLeftAction C N] [LinearModuleCategory C N k]
  {P : Type (max z t)} [Category.{t} P] [Abelian P] [Linear k P]
  (T : RelativeDeligneTensorProduct.{t,max z t} (C := C) (M := M) (N := N) (P := P) k)

/-- Both `m ↦ m ⊠ n` and `n ↦ m ⊠ n` preserve finite limits. They preserve
finite colimits by the defining property of the relative Deligne product. -/
theorem exterior_biexact :
    (∀ n, PreservesFiniteLimits (T.tensor.obj.first n)) ∧
      ∀ m, PreservesFiniteLimits (T.tensor.obj.second m) := by
  obtain ⟨A,F,lin⟩ := exists_finite_leftAlgebraPresentation (C := C) (M := M) k
  let (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2
  let (X : C) : PreservesFiniteLimits (actionLeft N X) := (actionLeft_exact X).1
  let U : RelativeDeligneTensorProduct.{t,max z t} (C := C) (M := M) (N := N)
      (P := LeftActionModules N A.X) k :=
    (LeftActionModules.relativeDeligne (N := N) (A := A.X) k).ofRightEquivalence F
  let G := (T.comparison U).functor
  let e : U.tensor.obj.toFunctor ≅ T.tensor.obj.toFunctor ⋙ G :=
    (BalancedBifunctor.forget.mapIso (T.comparisonTensorIso U)).symm
  constructor
  · intro n
    let := LeftActionModules.exterior_leftExact_first A.X n
    let : PreservesFiniteLimits (U.tensor.obj.first n) := inferInstanceAs
      (PreservesFiniteLimits (F.toFunctor ⋙ (LeftActionModules.balancedExterior A.X).first n))
    let : PreservesFiniteLimits (T.tensor.obj.first n ⋙ G) :=
      preservesFiniteLimits_of_natIso (Functor.isoWhiskerLeft (Prod.sectL M n) e)
    exact preservesFiniteLimits_of_reflects_of_preserves _ G
  · intro m
    let L := F.toFunctor.obj m
    let K := (LeftActionModules.balancedExterior (N := N) A.X).second L
    let i : K ≅ U.tensor.obj.second m := NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro n n' f
      change (LeftActionModules.exterior A.X).map (𝟙 L ×ₘ f) ≫ 𝟙 _ =
        𝟙 _ ≫ (LeftActionModules.exterior A.X).map (F.toFunctor.map (𝟙 m) ×ₘ f)
      rw [F.toFunctor.map_id, Category.id_comp, Category.comp_id])
    let : PreservesFiniteLimits K := LeftActionModules.exterior_leftExact_second (N := N) A.X L
    let : PreservesFiniteLimits (U.tensor.obj.second m) := preservesFiniteLimits_of_natIso i
    let : PreservesFiniteLimits (T.tensor.obj.second m ⋙ G) :=
      preservesFiniteLimits_of_natIso (Functor.isoWhiskerLeft (Prod.sectR m N) e)
    exact preservesFiniteLimits_of_reflects_of_preserves _ G

end RelativeDeligneTensorProduct
end CatLib
