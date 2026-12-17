/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:56:58 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberLaws
public import CatLib.FusionCategory.Frobenius.FiberProduct
public import CatLib.FusionCategory.Frobenius.DegreeOne

/-! # The finite algebra B/mB

Representability and the tensor product of columns construct the actual
connected algebra in the ambient braided fusion category. No fiber
functor on that category is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) (m : Ideal (InvariantAlgebra X)) [m.IsMaximal]

/-- The representing object with its comparison isomorphisms. -/
structure FiberModel where
  A : C
  equiv : ∀ U : C, (U ⟶ A) ≃ₗ[ℂ] ColumnFiber X U m
  nat : ∀ {U V : C} (g : U ⟶ V) (f : V ⟶ A),
    equiv U (g ≫ f) = fiberMap X m g (equiv V f)

def fiberModel : FiberModel X m := by
  let h := exists_fiber X m
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

namespace FiberModel
variable {X m} (D : FiberModel X m)
omit [m.IsMaximal]

/-- Homogeneous maps from all finite stages of the algebra. -/
def incl (n : ℕ) : obj X n ⟶ D.A :=
  (D.equiv _).symm (toColumnFiber X _ m (DirectSum.of (columns X _) n (𝟙 _)))

theorem equiv_comp {U : C} {n : ℕ} (f : U ⟶ obj X n) :
    D.equiv U (f ≫ D.incl n) =
      toColumnFiber X U m (DirectSum.of (columns X U) n f) := by
  rw [D.nat, incl, LinearEquiv.apply_symm_apply, fiberMap_mk, precomp_of, Category.comp_id]

theorem connected [m.IsMaximal] : Module.finrank ℂ (𝟙_ C ⟶ D.A) = 1 :=
  (D.equiv _).finrank_eq.trans (unitFiber_finrank X m)

/-- The homogeneous arrows detect equality on the entire fiber. -/
theorem joint {Y : C} (f g : D.A ⟶ Y)
    (h : ∀ n, D.incl n ≫ f = D.incl n ≫ g) : f = g := by
  have aux (x : ColumnModule X D.A) :
      (D.equiv D.A).symm (toColumnFiber X D.A m x) ≫ f =
      (D.equiv D.A).symm (toColumnFiber X D.A m x) ≫ g := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, LinearEquiv.map_zero, zero_comp, zero_comp]
    | add x y hx hy => rw [map_add, map_add, Preadditive.add_comp, Preadditive.add_comp, hx, hy]
    | of n x => rw [← equiv_comp, LinearEquiv.symm_apply_apply, Category.assoc, h, Category.assoc]
  obtain ⟨x, hx⟩ := toColumnFiber_surjective X D.A m (D.equiv D.A (𝟙 D.A))
  simpa only [hx, LinearEquiv.symm_apply_apply, Category.id_comp] using aux x

def product : D.A ⊗ D.A ⟶ D.A :=
  (D.equiv _).symm (fiberProduct X m D.A D.A (D.equiv _ (𝟙 _)) (D.equiv _ (𝟙 _)))

theorem equiv_product {U V : C} (x : U ⟶ D.A) (y : V ⟶ D.A) :
    D.equiv _ ((x ⊗ₘ y) ≫ D.product) =
      fiberProduct X m U V (D.equiv U x) (D.equiv V y) := by
  rw [D.nat, product, LinearEquiv.apply_symm_apply, ← fiberProduct_naturality,
    ← D.nat, ← D.nat, Category.comp_id, Category.comp_id]

theorem incl_mul (i j : ℕ) :
    BraidCoinvariants.mul X i j ≫ D.incl (i+j) = (D.incl i ⊗ₘ D.incl j) ≫ D.product := by
  apply (D.equiv _).injective
  rw [equiv_comp, equiv_product, incl, incl, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, fiberProduct_mk, columnProduct_of,
    id_tensorHom_id, Category.id_comp]

instance monObj : MonObj D.A := FiberLaws.monObj D.incl D.joint D.product D.incl_mul

instance commutative : IsCommMonObj D.A :=
  FiberLaws.commutative D.incl D.joint D.product D.incl_mul

theorem twist (t : BraidingTwist C) (hX : t.θ.hom.app X = 𝟙 X) :
    t.θ.hom.app D.A = 𝟙 D.A := FiberLaws.twist D.incl D.joint t hX

theorem equiv_unit : D.equiv (𝟙_ C) η[D.A] = toColumnFiber X (𝟙_ C) m 1 :=
  D.equiv_comp (π X 0)

/-- The map from the degree-one object to B/mB. -/
def generator : X ⟶ D.A := (degreeOneIso X).inv ≫ D.incl 1

theorem equiv_generator {U : C} (f : U ⟶ X) :
    D.equiv U (f ≫ D.generator) = fiberGenerator X U m f := by
  rw [generator, ← Category.assoc]
  exact D.equiv_comp _

theorem bijective [IsIso D.generator] (U : C) :
    Function.Bijective (fiberGenerator X U m) := by
  have eq : ⇑(fiberGenerator X U m) =
      D.equiv U ∘ (Iso.homCongr (Iso.refl U) (asIso D.generator)) := by
    funext f
    simp [Iso.homCongr_apply, equiv_generator]
  rw [eq]
  exact (D.equiv U).bijective.comp (Equiv.bijective _)

end FiberModel
end CatLib.Frobenius.BraidCoinvariants
