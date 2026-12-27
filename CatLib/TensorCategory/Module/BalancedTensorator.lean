/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:17:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.DeligneMonoidalDescent
public import CatLib.TensorCategory.Module.BalancedTensor

/-! # Tensor comparison on balanced products

The tensorator induced on exterior pairs respects both balancing
isomorphisms. Each square follows from tensor compatibility of the
two products and naturality of their balanced comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace ExteriorTensorator
variable {X P Q : Type*} [Category* X] [Category* P] [Category* Q]
    [MonoidalCategory X] [MonoidalCategory P] [MonoidalCategory Q]
    (U : X ⥤ P) [U.Monoidal] (F : P ⥤ Q) (V : X ⥤ Q) [V.Monoidal] (e : U ⋙ F ≅ V)
local notation "j" => comparison U F V e

/-- The tensor comparison intertwines compatible squares over product images. -/
theorem intertwines {x y x' y' : X}
    (a : U.obj x ⟶ U.obj x') (b : U.obj y ⟶ U.obj y')
    (a' : V.obj x ⟶ V.obj x') (b' : V.obj y ⟶ V.obj y')
    (r : U.obj (x ⊗ y) ⟶ U.obj (x' ⊗ y')) (s : V.obj (x ⊗ y) ⟶ V.obj (x' ⊗ y'))
    (ha : F.map a ≫ e.hom.app x' = e.hom.app x ≫ a')
    (hb : F.map b ≫ e.hom.app y' = e.hom.app y ≫ b')
    (hr : F.map r ≫ e.hom.app (x' ⊗ y') = e.hom.app (x ⊗ y) ≫ s)
    (hu : (a ⊗ₘ b) ≫ μ U x' y' = μ U x y ≫ r)
    (hv : (a' ⊗ₘ b') ≫ μ V x' y' = μ V x y ≫ s) :
    (F.map a ⊗ₘ F.map b) ≫ ((j).hom.app x').app y' =
      ((j).hom.app x).app y ≫ F.map (a ⊗ₘ b) := by
  apply (cancel_mono (F.map (μ U x' y') ≫ e.hom.app (x' ⊗ y'))).mp
  simp only [comparison_hom_app, assoc, ← F.map_comp_assoc, hu, Functor.Monoidal.δ_μ,
    Functor.Monoidal.δ_μ_assoc, F.map_id, id_comp, hr, Iso.inv_hom_id_app,
    Iso.inv_hom_id_app_assoc, comp_id]
  rw [tensorHom_comp_tensorHom_assoc, ha, hb, ← tensorHom_comp_tensorHom_assoc, hv]

end ExteriorTensorator
namespace BalancedBifunctor
variable {D M N P Q : Type*} [Category* D] [Category* M] [Category* N] [Category* P] [Category* Q]
    [MonoidalCategory D] [MonoidalCategory M] [MonoidalCategory N]
    [MonoidalCategory P] [MonoidalCategory Q]

omit [MonoidalCategory M] [MonoidalCategory N] [MonoidalCategory P] [MonoidalCategory Q] in
private theorem compare_balance [MonoidalRightAction D M] [MonoidalLeftAction D N]
    {U : BalancedBifunctor D M N P} {V : BalancedBifunctor D M N Q}
    {F : P ⥤ Q} (e : U.postcompose F ≅ V) {m : M} {d : D} {n : N} {x y : M × N}
    (a : x ⟶ (m ⊙ᵣ d,n)) (b : (m,d ⊙ₗ n) ⟶ y) :
    F.map (U.toFunctor.map a ≫ (U.balance m d n).hom ≫ U.toFunctor.map b) ≫ e.hom.hom.app y =
      e.hom.hom.app x ≫ V.toFunctor.map a ≫ (V.balance m d n).hom ≫ V.toFunctor.map b := by
  erw [F.map_comp, F.map_comp, assoc, assoc, e.hom.hom.naturality b,
    reassoc_of% e.hom.comm, reassoc_of% e.hom.hom.naturality a]

open ExteriorTensorator

/-- Balancing can be moved through the exterior tensorator in either input. -/
theorem TensorCompatible.comparison_balanced (R : D ⥤ Center M) (L : D ⥤ Center N)
    [R.Monoidal] [L.Monoidal] :
    letI := RestrictAction.right (R ⋙ Center.forget M) M
    letI := RestrictAction.action (L ⋙ Center.forget N) N
    ∀ (U : BalancedBifunctor D M N P) (F : P ⥤ Q) (V : BalancedBifunctor D M N Q)
      [U.toFunctor.Monoidal] [V.toFunctor.Monoidal] (e : U.postcompose F ≅ V),
      TensorCompatible R L U → TensorCompatible R L V →
      let j := comparison U.toFunctor F V.toFunctor (forget.mapIso e)
      ∀ (x y : M) (d : D) (u v : N),
        (F.map (U.balance x d u).hom ▷ F.obj (U.toFunctor.obj (y,v)) ≫
            (j.hom.app (x,d ⊙ₗ u)).app (y,v) =
          (j.hom.app (x ⊙ᵣ d,u)).app (y,v) ≫ F.map ((U.balance x d u).hom ▷ U.toFunctor.obj (y,v))) ∧
        (F.obj (U.toFunctor.obj (x,u)) ◁ F.map (U.balance y d v).hom ≫
            (j.hom.app (x,u)).app (y,d ⊙ₗ v) =
          (j.hom.app (x,u)).app (y ⊙ᵣ d,v) ≫ F.map (U.toFunctor.obj (x,u) ◁ (U.balance y d v).hom)) := by
  let := RestrictAction.right (R ⋙ Center.forget M) M
  let := RestrictAction.action (L ⋙ Center.forget N) N
  intro U F V _ _ e hu hv j x y d u v
  constructor
  · have w := intertwines U.toFunctor F V.toFunctor (forget.mapIso e)
      (U.balance x d u).hom (𝟙 (U.toFunctor.obj (y,v))) (V.balance x d u).hom
      (𝟙 (V.toFunctor.obj (y,v))) _ _ (e.hom.comm x d u) (by simp)
      (compare_balance e (m := x ⊗ y) (d := d) (n := u ⊗ v)
        (((α_ x (R.obj d).1 y).hom ≫ x ◁ ((R.obj d).2.β y).hom ≫
          (α_ x y (R.obj d).1).inv) ×ₘ 𝟙 (u ⊗ v))
        (𝟙 (x ⊗ y) ×ₘ (α_ (L.obj d).1 u v).inv))
      (by rw [tensorHom_id]; exact hu.1 x y d u v) (by rw [tensorHom_id]; exact hv.1 x y d u v)
    simpa only [F.map_id,tensorHom_id] using w
  · have w := intertwines U.toFunctor F V.toFunctor (forget.mapIso e)
      (𝟙 (U.toFunctor.obj (x,u))) (U.balance y d v).hom (𝟙 (V.toFunctor.obj (x,u)))
      (V.balance y d v).hom _ _ (by simp) (e.hom.comm y d v)
      (compare_balance e (m := x ⊗ y) (d := d) (n := u ⊗ v)
        ((α_ x y (R.obj d).1).inv ×ₘ 𝟙 (u ⊗ v))
        (𝟙 (x ⊗ y) ×ₘ ((α_ (L.obj d).1 u v).inv ≫
          ((L.obj d).2.β u).hom ▷ v ≫ (α_ u (L.obj d).1 v).hom)))
      (by rw [id_tensorHom]; exact hu.2 x y d u v) (by rw [id_tensorHom]; exact hv.2 x y d u v)
    simpa only [F.map_id,id_tensorHom] using w

end BalancedBifunctor
end CatLib
