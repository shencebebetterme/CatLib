/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:46:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ContractionAlgebra
public import CatLib.CategoryTheory.Monoidal.SymmetricSummand

/-! # Splitting a prescribed point after extension of scalars

For Deligne's splitting of exact sequences (§2.10 of *Catégories tensorielles*),
one needs a linear form taking the value one on a given inclusion of the unit.
Creation by that point is nonnilpotent on the family of truncated symmetric
powers. Localize the commutative operator algebra at the corresponding element.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
open OperatorFamily
open scoped MonObj
variable {C : Type*} [Category* C] [MonoidalCategory C] {X : C}
local notation "U" => 𝟙_ C

namespace AlternatingPower

/-- Remove the trailing units in the tensor power of the unit. -/
def unitPower : ∀ n, obj (U) n ≅ (U)
  | 0 => Iso.refl _
  | n+1 => (ρ_ (obj (U) n)) ≪≫ unitPower n

variable [SymmetricCategory C] [HasRightDual X] (f : 𝟙_ C ⟶ X) [Mono f]

theorem mono_map_point (n : ℕ) : Mono (map f n) := by
  let : HasLeftDual X := BraidedCategory.hasLeftDualOfHasRightDual
  let := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  induction n with
  | zero => exact inferInstanceAs (Mono (𝟙 (U)))
  | succ n ih =>
    have : Mono (obj (U) n ◁ f) := by
      let j := unitPower (C := C) n
      have : Mono (obj (U) n ◁ f ≫ j.hom ▷ X ≫ (λ_ X).hom) := by
        rw [whisker_exchange_assoc, leftUnitor_naturality]
        infer_instance
      exact mono_of_mono _ (j.hom ▷ X ≫ (λ_ X).hom)
    rw [map, tensorHom_def']
    exact mono_comp (obj (U) n ◁ f) ((tensorRight X).map (map f n))

theorem map_point_ne_zero [HasZeroMorphisms C] (nz : ¬ IsZero (U)) (n : ℕ) :
    map f n ≠ 0 := by
  let := mono_map_point f n
  intro h
  apply nz
  apply IsZero.of_iso _ (unitPower n).symm
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (map f n), Category.id_comp, zero_comp, h]

end AlternatingPower

variable (k : Type*) [Field k] [CharZero k] [SymmetricCategory C]
namespace TruncatedSymmetric
open AlternatingPower
variable [Preadditive C] [MonoidalPreadditive C] [Linear k C] (f : 𝟙_ C ⟶ X)

/-- A pure power of a point is symmetric. -/
theorem map_point_symmetric (i : ℕ) :
    map f i ≫ symmetrizer k X i = map f i := by
  change map f i ≫ ((i.factorial : k)⁻¹ • total false X i) = _
  rw [Linear.comp_smul, ← natural_sum, ← Linear.smul_comp]
  change symmetrizer k (U) i ≫ _ = _
  rw [symmetrizer_unit, Category.id_comp]

variable [HasFiniteBiproducts C]

/-- Creation by a fixed point on all truncations. -/
abbrev create : ∀ n, End (space X n) :=
  scalar k (space X) (OperatorFamily.pre (raise k X) f)

/-- Repeated creation from degree zero produces the pure tensor power. -/
theorem create_entry (n i : ℕ) (h : i < n+1) :
    (unitPower i).hom ≫ biproduct.ι (piece X n) ⟨0, by omega⟩ ≫
      (create k f n ^ i).asHom ≫ biproduct.π (piece X n) ⟨i,h⟩ = map f i := by
  induction i with
  | zero =>
    change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ = 𝟙 _
    rw [Category.id_comp, Category.id_comp, biproduct.ι_π_self]
  | succ i ih =>
    rw [pow_succ']
    change ((ρ_ (obj (U) i)).hom ≫ (unitPower i).hom) ≫ _ ≫
      ((create k f n ^ i).asHom ≫ (ρ_ _).inv ≫ space X n ◁ f ≫ raise k X n) ≫ _ = _
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      raise_π, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    rw [← Category.assoc (create k f n ^ i).asHom, ← Category.assoc (biproduct.ι _ _),
      ← Category.assoc (unitPower i).hom, ih (by omega), rightUnitor_inv_naturality_assoc,
      Iso.hom_inv_id_assoc, ← tensorHom_def_assoc, ← map, map_point_symmetric]

end TruncatedSymmetric

open TruncatedSymmetric EndLocalization
variable [Abelian C] [MonoidalPreadditive C] [MonoidalClosed C] [HasProducts.{0} C]
    [HasCoproducts.{0} C] [HasColimitsOfShape ℕ C] [IsFinitelyPresentable.{0} (𝟙_ C)]
    [Linear k C] [MonoidalLinear k C]
attribute [local instance] Abelian.hasFiniteBiproducts

include k in
/-- A form with coefficients in a nonzero commutative algebra, normalized at
a prescribed point. No Schur finiteness is needed to split exact sequences. -/
theorem exists_point_algebra [HasRightDual X] (nz : ¬ IsZero (U)) (f : 𝟙_ C ⟶ X) [Mono f] :
    ∃ (B : C) (_ : MonObj B) (_ : IsCommMonObj B) (v : X ⟶ B),
      ¬ IsZero B ∧ f ≫ v = η[B] := by
  let a : OperatorFamily (space X) X := raise k X
  have c : CommutingPair a a := ⟨raise_comm k X, raise_comm k X, raise_comm k X⟩
  obtain ⟨R,m,r,u,v,_,hv,_,one,mul⟩ := c.generated
  let z := f ≫ v
  have hz : u.pre z = a.pre f := by rw [show z = f ≫ v from rfl, ← pre_comp, hv]
  have survives_pow (n : ℕ) : η[R] ≫ (times z ^ n).asHom ≠ 0 := by
    intro h
    have hn : scalar k (space X) (a.pre f) ^ n = 0 := by
      rw [← hz, ← u.scalar_power k one mul, h, pre_zero, map_zero]
    have e : create k f n ^ n = 0 := by
      simpa only [Pi.pow_apply, Pi.zero_apply] using congrFun hn n
    apply AlternatingPower.map_point_ne_zero f nz n
    rw [← create_entry k f n n (by omega), e]
    simp
  let L := EndLocalization.obj (times z)
  let j := stage (times z)
  let : MonObj L := algebra z
  let : IsCommMonObj L := commutative z
  refine ⟨L, inferInstance, inferInstance, v ≫ j 1, ?_, ?_⟩
  · intro h
    exact survives (times z) _ survives_pow (h.eq_of_tgt _ _)
  · rw [← Category.assoc]
    change z ≫ j 1 = η[R] ≫ j 0
    exact (congrArg (· ≫ j 1) (one_times z).symm).trans (by
      rw [Category.assoc]
      exact congrArg (η[R] ≫ ·) (step (times z) 0))

end CatLib
