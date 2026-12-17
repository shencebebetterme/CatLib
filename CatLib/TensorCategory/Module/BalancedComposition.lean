/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:32:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligne

/-! # Morphisms through the balancing of a bifunctor

A pair `f : m ⟶ p · x`, `g : x · n ⟶ q` defines a map `B(m,n) ⟶ B(p,q)`.
It is dinatural in `x`. Two such maps compose by using the tensor product of
the two middle objects, in the order dictated by the right action.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
variable {D M N E : Type*} [Category* D] [MonoidalCategory D] [Category* M] [Category* N]
  [Category* E] [MonoidalRightAction D M] [MonoidalLeftAction D N]
  (B : BalancedBifunctor D M N E)
  {m p r : M} {n q s : N} {x y : D}

local notation "L" f:max n:max => B.toFunctor.map (f ×ₘ 𝟙 n)
local notation "R" m:max g:max => B.toFunctor.map (𝟙 m ×ₘ g)

/-- Apply `B(f,id)`, move `x` across the balancing, then apply `B(id,g)`. -/
def contract (x : D) (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q) :
    B.toFunctor.obj (m,n) ⟶ B.toFunctor.obj (p,q) :=
  L f n ≫ (B.balance p x n).hom ≫ R p g

@[reassoc] private theorem first_comp (f : m ⟶ p) (g : p ⟶ r) (n : N) :
    L f n ≫ L g n = L (f ≫ g) n := by rw [← B.toFunctor.map_comp]; simp

@[reassoc] private theorem second_comp (m : M) (f : n ⟶ q) (g : q ⟶ s) :
    R m f ≫ R m g = R m (f ≫ g) := by rw [← B.toFunctor.map_comp]; simp

@[reassoc] private theorem exchange (f : m ⟶ p) (g : n ⟶ q) :
    R m g ≫ L f q = L f n ≫ R p g := by simp [← B.toFunctor.map_comp]

@[reassoc] theorem balance_first (f : m ⟶ p) (x : D) (n : N) :
    (B.balance m x n).hom ≫ L f (x ⊙ₗ n) =
      L (f ⊵ᵣ x) n ≫ (B.balance p x n).hom := by
  simpa using (B.naturality f (𝟙 x) (𝟙 n)).symm

@[reassoc] theorem balance_second (m : M) (x : D) (g : n ⟶ q) :
    R (m ⊙ᵣ x) g ≫ (B.balance m x q).hom =
      (B.balance m x n).hom ≫ R m (x ⊴ₗ g) := by
  simpa using B.naturality (𝟙 m) (𝟙 x) g

@[reassoc] theorem balance_tensor (m : M) (y x : D) (n : N) :
    (B.balance (m ⊙ᵣ y) x n).hom ≫ (B.balance m y (x ⊙ₗ n)).hom =
      L (αᵣ m y x).inv n ≫ (B.balance m (y ⊗ x) n).hom ≫ R m (αₗ y x n).hom := by
  rw [← B.associativity, first_comp_assoc, Iso.inv_hom_id]
  rw [show (𝟙 ((m ⊙ᵣ y) ⊙ᵣ x) ×ₘ 𝟙 n) = 𝟙 _ from rfl, B.toFunctor.map_id, Category.id_comp]

/-- Moving a map `a : x ⟶ y` between the two legs leaves the contraction unchanged. -/
theorem contract_dinatural (a : x ⟶ y) (f : m ⟶ p ⊙ᵣ x) (g : y ⊙ₗ n ⟶ q) :
    B.contract y (f ≫ p ⊴ᵣ a) g = B.contract x f (a ⊵ₗ n ≫ g) := by
  have h : L (p ⊴ᵣ a) n ≫ (B.balance p y n).hom =
      (B.balance p x n).hom ≫ R p (a ⊵ₗ n) := by
    simpa using B.naturality (𝟙 p) a (𝟙 n)
  rw [contract,contract,← first_comp_assoc,reassoc_of% h,second_comp]

/-- The unit contraction is the map of an ordinary pair of arrows. -/
theorem contract_unit (f : m ⟶ p) (g : n ⟶ q) :
    B.contract (𝟙_ D) (f ≫ (ρᵣ[D] p).inv) ((λₗ[D] n).hom ≫ g) =
      B.toFunctor.map (f ×ₘ g) := by
  rw [contract, ← second_comp, reassoc_of% B.unit, first_comp_assoc]
  simp [← B.toFunctor.map_comp]

/-- The product of the middle objects of two successive contractions is `y ⊗ x`. -/
theorem contract_comp (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q)
    (u : p ⟶ r ⊙ᵣ y) (v : y ⊙ₗ q ⟶ s) :
    B.contract x f g ≫ B.contract y u v =
      B.contract (y ⊗ x) (f ≫ u ⊵ᵣ x ≫ (αᵣ r y x).inv)
        ((αₗ y x n).hom ≫ y ⊴ₗ g ≫ v) := by
  simp only [contract,Category.assoc]
  rw [exchange_assoc,balance_first_assoc,balance_second_assoc,balance_tensor_assoc]
  simp only [first_comp_assoc,second_comp]

/-- A balanced natural transformation is natural for all contractions. -/
theorem Hom.contract_naturality {B B' : BalancedBifunctor D M N E} (a : B ⟶ B')
    (x : D) (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q) :
    B.contract x f g ≫ a.hom.app (p,q) = a.hom.app (m,n) ≫ B'.contract x f g := by
  rw [contract,contract,Category.assoc,Category.assoc,a.hom.naturality,
    reassoc_of% a.comm, a.hom.naturality_assoc]

theorem postcompose_contract {A : Type*} [Category* A] (F : E ⥤ A)
    (x : D) (f : m ⟶ p ⊙ᵣ x) (g : x ⊙ₗ n ⟶ q) :
    (B.postcompose F).contract x f g = F.map (B.contract x f g) := by
  simp only [contract,postcompose,Functor.comp_map,Functor.map_comp,Functor.mapIso_hom]

end CatLib.BalancedBifunctor
