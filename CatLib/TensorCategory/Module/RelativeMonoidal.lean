/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:19:47 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedTensorator
public import CatLib.TensorCategory.Module.RelativeBilinear

/-! # Monoidal descent for a relative Deligne product

Separate right exactness and the two balancing laws suffice to extend
the tensor comparison. The same detection argument as for an ordinary
Deligne product gives coherence.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Category Limits MonoidalCategory Functor MonoidalCategory.Functor
open Functor.LaxMonoidal Functor.OplaxMonoidal DeligneTensorProduct
open BalancedBifunctor
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u v
variable {k : Type*} [Field k] {D M N P : Type*} {Q : Type u}
    [Category* D] [Category* M] [Category* N] [Category* P] [Category.{v} Q]
    [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
    [Linear k M] [Linear k N] [Linear k P] [Linear k Q]
    [MonoidalCategory D] [MonoidalCategory M] [MonoidalCategory N]
    [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
    [∀ X : P, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : P, PreservesFiniteColimits (tensorRight X)]
    [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear k Q]
    [∀ X : Q, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : Q, PreservesFiniteColimits (tensorRight X)]
    (R : D ⥤ Center M) (L : D ⥤ Center N) [R.Monoidal] [L.Monoidal]

/-- A linear right exact comparison of compatible pairings inherits
a monoidal structure realizing its prescribed balanced comparison. -/
theorem exists_monoidal_of_balanced :
    letI := RestrictAction.right (R ⋙ Center.forget M) M
    letI := RestrictAction.action (L ⋙ Center.forget N) N
    ∀ (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)
      (F : P ⥤ Q) [F.Linear k] [PreservesFiniteColimits F] (V : BalancedBifunctor D M N Q)
      [T.tensor.obj.toFunctor.Monoidal] [V.toFunctor.Monoidal] (e : T.tensor.obj.postcompose F ≅ V),
      TensorCompatible R L T.tensor.obj → TensorCompatible R L V →
      ∃ _ : F.Monoidal,
        let i : T.tensor.obj.toFunctor ⋙ F ≅ V.toFunctor := forget.mapIso e
        i.hom.IsMonoidal := by
  let := RestrictAction.right (R ⋙ Center.forget M) M
  let := RestrictAction.action (L ⋙ Center.forget N) N
  intro T F _ _ V _ _ e hu hv
  let U := T.tensor.obj.toFunctor
  let i : U ⋙ F ≅ V.toFunctor := forget.mapIso e
  let j := ExteriorTensorator.comparison U F V.toFunctor i
  have w := TensorCompatible.comparison_balanced R L T.tensor.obj F V e hu hv
  obtain ⟨a,ha,_⟩ := T.existsUnique_iso₂ (tensorPre_bilinear F) (tensorPost_bilinear F)
    j (fun m d n y => (w m y.1 d n y.2).1) (fun x m d n => (w x.1 m d x.2 n).2)
  let core := coreMonoidalOfTensorator (k := k) F U V.toFunctor i T.ext_on_pairs a ha
  let mon : F.Monoidal := core.toMonoidal
  refine ⟨mon,?_⟩
  have unit : ε F = ε V.toFunctor ≫ i.inv.app _ ≫ F.map (η U) := rfl
  have tensor (x y : M × N) : μ F (U.obj x) (U.obj y) =
      (i.hom.app x ⊗ₘ i.hom.app y) ≫ μ V.toFunctor x y ≫ i.inv.app (x ⊗ y) ≫ F.map (δ U x y) :=
    ha x y
  change i.hom.IsMonoidal
  refine ⟨?_, fun x y => ?_⟩
  · simp [unit]
  · simp [tensor]

end CatLib.RelativeDeligneTensorProduct
