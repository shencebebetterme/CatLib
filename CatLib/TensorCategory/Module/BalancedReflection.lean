/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:12:23 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedComposition
public import CatLib.TensorCategory.Module.LineatorUnit
public import CatLib.TensorCategory.Module.LeftSlices
public import CatLib.TensorCategory.Module.RightLinearOpposite

/-!
# Reflection of right module coherence through a balanced pairing

If a comparison of pairings is balanced and the functor in the second
slot is a module functor, then a faithful slice in the first slot
detects the right module laws of the first comparison functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {B M N X M' N' X' : Type*} [Category* B] [MonoidalCategory B]
    [Category* M] [Category* N] [Category* X] [Category* M'] [Category* N'] [Category* X']
    [MonoidalRightAction B M] [MonoidalLeftAction B N]
    [MonoidalRightAction B M'] [MonoidalLeftAction B N']
    (P : BalancedBifunctor B M N X) (Q : BalancedBifunctor B M' N' X')
    (F : M ⥤ M') (G : N ⥤ N') (H : X ⥤ X') [G.LeftLinear B]

/-- The balance square, without assuming the right module coherence laws. -/
structure LiftRight where
  i : P.toFunctor ⋙ H ≅ F.prod G ⋙ Q.toFunctor
  t (m : M) (x : B) : F.obj m ⊙ᵣ x ≅ F.obj (m ⊙ᵣ x)
  natural {m m' : M} (f : m ⟶ m') (x : B) :
    F.map f ⊵ᵣ x ≫ (t m' x).hom = (t m x).hom ≫ F.map (f ⊵ᵣ x)
  balance (m : M) (x : B) (n : N) :
    (Q.first (G.obj n)).map (t m x).hom ≫ i.inv.app (m ⊙ᵣ x,n) ≫ H.map (P.balance m x n).hom =
      (Q.balance (F.obj m) x (G.obj n)).hom ≫ (Q.second (F.obj m)).map (μₗ G x n) ≫
        i.inv.app (m,x ⊙ₗ n)

namespace LiftRight
variable {P Q F G H} (j : LiftRight P Q F G H)
attribute [reassoc] balance natural

@[reassoc] theorem first {m p : M} (f : m ⟶ p) (n : N) :
    (Q.first (G.obj n)).map (F.map f) ≫ j.i.inv.app (p,n) =
      j.i.inv.app (m,n) ≫ H.map ((P.first n).map f) := by
  have h := j.i.inv.naturality (f ×ₘ 𝟙 n)
  change Q.toFunctor.map (F.map f ×ₘ G.map (𝟙 n)) ≫ _ = _ at h
  rw [G.map_id] at h
  exact h

@[reassoc] theorem second (m : M) {n p : N} (f : n ⟶ p) :
    (Q.second (F.obj m)).map (G.map f) ≫ j.i.inv.app (m,p) =
      j.i.inv.app (m,n) ≫ H.map ((P.second m).map f) := by
  have h := j.i.inv.naturality (𝟙 m ×ₘ f)
  change Q.toFunctor.map (F.map (𝟙 m) ×ₘ G.map f) ≫ _ = _ at h
  rw [F.map_id] at h
  exact h

variable (n : N) [(Q.first (G.obj n)).Faithful]
include n

theorem map (m : M) {x y : B} (f : x ⟶ y) :
    F.obj m ⊴ᵣ f ≫ (j.t m y).hom = (j.t m x).hom ≫ F.map (m ⊴ᵣ f) := by
  apply (Q.first (G.obj n)).map_injective
  apply (cancel_mono (j.i.inv.app (m ⊙ᵣ y,n) ≫ H.map (P.balance m y n).hom)).mp
  have a : (Q.first (G.obj n)).map (F.obj m ⊴ᵣ f) ≫ (Q.balance (F.obj m) y (G.obj n)).hom =
      (Q.balance (F.obj m) x (G.obj n)).hom ≫ (Q.second (F.obj m)).map (f ⊵ₗ G.obj n) := by
    simpa [BalancedBifunctor.first,BalancedBifunctor.second] using Q.naturality (𝟙 (F.obj m)) f (𝟙 (G.obj n))
  have b : (P.first n).map (m ⊴ᵣ f) ≫ (P.balance m y n).hom =
      (P.balance m x n).hom ≫ (P.second m).map (f ⊵ₗ n) := by
    simpa [BalancedBifunctor.first,BalancedBifunctor.second] using P.naturality (𝟙 m) f (𝟙 n)
  erw [Functor.map_comp,Functor.map_comp,Category.assoc,j.balance,reassoc_of% a,
    ← (Q.second (F.obj m)).map_comp_assoc,μₗ_naturality_left,(Q.second (F.obj m)).map_comp,Category.assoc,j.second,
    Category.assoc,j.first_assoc,← H.map_comp,b,H.map_comp,j.balance_assoc]
  rfl

theorem tensor (m : M) (x y : B) :
    (αᵣ (F.obj m) x y).inv ≫ (j.t m (x ⊗ y)).hom =
      (j.t m x).hom ⊵ᵣ y ≫ (j.t (m ⊙ᵣ x) y).hom ≫ F.map (αᵣ m x y).inv := by
  let L := Q.first (G.obj n)
  let R := Q.second (F.obj m)
  have a : (P.first n).map (αᵣ m x y).inv ≫ (P.balance m (x ⊗ y) n).hom ≫
      (P.second m).map (αₗ x y n).hom =
    (P.balance (m ⊙ᵣ x) y n).hom ≫ (P.balance m x (y ⊙ₗ n)).hom :=
    (P.balance_tensor m x y n).symm
  have b : L.map (αᵣ (F.obj m) x y).inv ≫ (Q.balance (F.obj m) (x ⊗ y) (G.obj n)).hom ≫
      R.map (αₗ x y (G.obj n)).hom =
    (Q.balance (F.obj m ⊙ᵣ x) y (G.obj n)).hom ≫ (Q.balance (F.obj m) x (y ⊙ₗ G.obj n)).hom :=
    (Q.balance_tensor _ _ _ _).symm
  have d : L.map ((j.t m x).hom ⊵ᵣ y) ≫ (Q.balance (F.obj (m ⊙ᵣ x)) y (G.obj n)).hom =
    (Q.balance (F.obj m ⊙ᵣ x) y (G.obj n)).hom ≫ (Q.first (y ⊙ₗ G.obj n)).map (j.t m x).hom :=
    (Q.balance_first _ _ _).symm
  have e : (Q.second (F.obj m ⊙ᵣ x)).map (μₗ G y n) ≫ (Q.balance (F.obj m) x (G.obj (y ⊙ₗ n))).hom =
    (Q.balance (F.obj m) x (y ⊙ₗ G.obj n)).hom ≫ R.map (x ⊴ₗ μₗ G y n) :=
    Q.balance_second _ _ _
  apply L.map_injective
  apply (cancel_mono (j.i.inv.app (m ⊙ᵣ (x ⊗ y),n) ≫ H.map (P.balance m (x ⊗ y) n).hom ≫
    H.map ((P.second m).map (αₗ x y n).hom))).mp
  simp only [L.map_comp,Category.assoc]
  erw [j.balance_assoc,← j.second,← R.map_comp_assoc,μₗ_associativity,
    R.map_comp,R.map_comp,Category.assoc,Category.assoc,reassoc_of% b]
  erw [j.first_assoc,← H.map_comp,← H.map_comp,a,H.map_comp,j.balance_assoc,
    reassoc_of% d,← Q.map_exchange_assoc,j.balance,reassoc_of% e]

@[instance_reducible] def linear : F.LeftLinear Bᴹᵒᵖ :=
  ModuleLineator.ofTensor F (fun x m => j.t m x.unmop)
    (fun f m => j.map n m f.unmop) (fun x _ _ f => j.natural f x.unmop)
    (fun x y m => j.tensor n m y.unmop x.unmop)

end LiftRight
end CatLib.BalancedBifunctor
