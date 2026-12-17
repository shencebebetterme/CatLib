/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:29:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SuperCoefficients
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.LinearAlgebra.Pi

/-! # Homogeneous bases and reduction to matrices

A homogeneous frame displays an object as a finite sum of even and
odd lines by explicit maps. This form also makes sense without chosen
biproducts. Reducing the entries against one unit character gives
functorial matrices on the resulting coordinate spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open OddLine Preadditive

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    {L X Y Z : C}

/-- A homogeneous basis of an object relative to a chosen odd line. -/
structure SuperFrame (L X : C) where
  ι : Type
  [finite : Fintype ι]
  [dec : DecidableEq ι]
  degree : ι → Bool
  i : ∀ j, line L (degree j) ⟶ X
  p : ∀ j, X ⟶ line L (degree j)
  retract : ∀ j, i j ≫ p j = 𝟙 _
  orth : ∀ j l, j ≠ l → i j ≫ p l = 0
  total : ∑ j, p j ≫ i j = 𝟙 _

namespace SuperFrame
attribute [instance] finite dec

/-- A direct sum decomposition provides a homogeneous frame. -/
def ofIso [HasFiniteBiproducts C] {n : ℕ} (q : Fin n → Bool)
    (e : X ≅ ⨁ fun j => line L (q j)) : SuperFrame L X where
  ι := Fin n
  degree := q
  i j := biproduct.ι (fun j => line L (q j)) j ≫ e.inv
  p j := e.hom ≫ biproduct.π (fun j => line L (q j)) j
  retract j := by simp
  orth j l h := by simp [h]
  total := by
    simp only [Category.assoc, ← comp_sum]
    simp only [← Category.assoc (biproduct.π _ _), ← sum_comp, biproduct.total,
      Category.id_comp, Iso.hom_inv_id]

/-- The singleton frame of the unit, transported to any isomorphic object. -/
def unit (L : C) (e : 𝟙_ C ≅ X) : SuperFrame L X where
  ι := Unit
  degree _ := false
  i _ := e.hom
  p _ := e.inv
  retract _ := e.hom_inv_id
  orth _ _ h := (h (Subsingleton.elim _ _)).elim
  total := by simp

variable [SymmetricCategory C] [MonoidalPreadditive C]
    {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
    {K : Type*} [Field K] [Algebra k K] (u : OddLine L) (t : UnitCharacter k C K)
    (P : SuperFrame L X) (Q : SuperFrame L Y) (R : SuperFrame L Z) {a : Bool}

/-- Coordinates of a vector of arbitrary parity. -/
def coords (x : line L a ⟶ X) : P.ι → K := fun j => u.eval t (x ≫ P.p j)

@[simp] theorem coords_i (j : P.ι) : P.coords u t (P.i j) = Pi.single j 1 := by
  funext l
  by_cases e : l = j
  · subst l
    simp [coords,P.retract]
  · simp [coords,P.orth _ _ (Ne.symm e), e]

@[simp] theorem coords_neg (x : line L a ⟶ X) :
    P.coords u t (-x) = -P.coords u t x := by
  funext j
  simp [coords]

@[simp] theorem coords_cast {b : Bool} (e : a = b) (x : line L b ⟶ X) :
    P.coords u t (eqToHom (congrArg (line L) e) ≫ x) = P.coords u t x := by
  subst b
  simp

/-- Extensionality on the homogeneous basis. -/
theorem linear_ext {M : Type*} [AddCommGroup M] [Module K M]
    {f g : (P.ι → K) →ₗ[K] M}
    (h : ∀ j, f (P.coords u t (P.i j)) = g (P.coords u t (P.i j))) : f = g := by
  apply (LinearEquiv.piRing K M P.ι K).injective
  funext j
  simpa only [coords_i, LinearEquiv.piRing_apply] using h j

/-- The linear map with columns given by the images of basis vectors. -/
def map (f : X ⟶ Y) : (P.ι → K) →ₗ[K] (Q.ι → K) :=
  (LinearEquiv.piRing K (Q.ι → K) P.ι K).symm fun j => Q.coords u t (P.i j ≫ f)

variable [CharZero k]

theorem map_coords (f : X ⟶ Y) (x : line L a ⟶ X) :
    P.map u t Q f (P.coords u t x) = Q.coords u t (x ≫ f) := by
  funext j
  simp only [map, LinearEquiv.piRing_symm_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, coords, ← u.eval_comp, ← map_sum, Category.assoc]
  simp only [← comp_sum, ← Category.assoc (P.p _), ← sum_comp, P.total, Category.id_comp]

@[simp] theorem map_id : P.map u t P (𝟙 X) = LinearMap.id := by
  apply P.linear_ext u t
  intro j
  rw [map_coords, Category.comp_id, LinearMap.id_apply]

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.map u t R (f ≫ g) = (Q.map u t R g).comp (P.map u t Q f) := by
  apply P.linear_ext u t
  intro j
  rw [LinearMap.comp_apply, map_coords, map_coords, map_coords, Category.assoc]

theorem map_add (f g : X ⟶ Y) :
    P.map u t Q (f + g) = P.map u t Q f + P.map u t Q g := by
  apply P.linear_ext u t
  intro j
  rw [LinearMap.add_apply,map_coords,map_coords,map_coords]
  ext
  simp [coords,comp_add,add_comp]

theorem map_smul (r : k) (f : X ⟶ Y) :
    P.map u t Q (r • f) = r • P.map u t Q f := by
  apply P.linear_ext u t
  intro j
  rw [LinearMap.smul_apply,map_coords,map_coords]
  ext
  simp [coords,Linear.comp_smul,Linear.smul_comp]

/-- Changing frames along an isomorphism. -/
def equiv (e : X ≅ Y) : (P.ι → K) ≃ₗ[K] (Q.ι → K) :=
  LinearEquiv.ofLinearMap (P.map u t Q e.hom) (Q.map u t P e.inv)
    (by rw [← map_comp,Iso.inv_hom_id,map_id])
    (by rw [← map_comp,Iso.hom_inv_id,map_id])

theorem equiv_coords (e : X ≅ Y) (x : line L a ⟶ X) :
    P.equiv u t Q e (P.coords u t x) = Q.coords u t (x ≫ e.hom) :=
  P.map_coords u t Q e.hom x

end SuperFrame
end CatLib
