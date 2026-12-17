/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:09:50 +08:00
-/
module

public import CatLib.AlgebraicGeometry.UnitOrbits
public import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps
public import CatLib.FusionCategory.Deformation.TensoratorGauge
public import CatLib.FusionCategory.Rigidity.SecondVanishing

/-!
# Finitely many strong monoidal structures on a fixed linear functor

Embed comparisons into the finite-dimensional space of two-cochains. The units
of `End(F)` act regularly by changes of gauge. The tangent space to the
associativity equation is `ker d₂` and the orbit differential is `d₁`.
Conventional cohomological vanishing now gives a finite quotient, without
assuming rigidity or semisimplicity of the target category.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.31.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory CatLib.Affine
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [MultifusionCategory k C] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D] (F : C ⥤ D) [F.Additive]
  [∀ X Y : D, Module.Finite k (X ⟶ Y)]

omit [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- `End(F)` is a finite-dimensional algebra. -/
theorem finite_end : Module.Finite k (End F) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  have := Semisimple.finite_natural_maps (IsMultifusionCategory.semisimple (k := k)) F F k
  exact End.linearEquiv.symm.finiteDimensional

omit [MonoidalLinear k D] in
/-- Two-cochains are determined by their finitely many components at simple pairs. -/
theorem finite_twoCochain : Module.Finite k (TwoCochain F) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  have (i : SimpleClass C) : Module.Finite k
      ((curriedTensorPre F).obj i.rep ⟶ (curriedTensorPost F).obj i.rep) := by
    let : ((curriedTensorPre F).obj i.rep).Additive :=
      inferInstanceAs (F ⋙ tensorLeft (F.obj i.rep)).Additive
    exact Semisimple.finite_natural_maps ss _ _ k
  exact Semisimple.finite_natural_maps ss (curriedTensorPre F) (curriedTensorPost F) k

namespace TensoratorSpace

variable {F} [IsAlgClosed k]

omit [F.Additive] [∀ X Y : D, Module.Finite k (X ⟶ Y)] in
/-- A regular action of `Aut(F)` with differential `d₁`. -/
theorem regular_changeBasis [Module.Finite k (End F)]
    [Module.Finite k (TwoCochain F)] (x : TensoratorSpace F) :
    (unitParameters k (End F)).Regular (fun g => (changeBasis x g).val)
      (fun a => letI := structureOf x; d₁ F k a.asHom) := by
  have h := (regular_inv k (End F)).bilinear
    ((regular_unit k (End F)).bilinear (regular_unit k (End F)) (gaugeInputs F k x.val))
    (gaugeOutput F k)
  have e : (fun g => (changeBasis x g).val) =
      fun g : (End F)ˣ => gaugeOutput F k g.inv (gaugeInputs F k x.val g.val g.val) := by
    funext g
    ext X Y
    exact (changeBasis_app x g X Y).trans (Category.assoc _ _ _).symm
  rw [e]
  let := structureOf x
  have hd (a : End F) :
      gaugeOutput F k (-a) (gaugeInputs F k x.val 1 1) +
        gaugeOutput F k 1 (gaugeInputs F k x.val a 1 + gaugeInputs F k x.val 1 a) =
          d₁ F k a.asHom := by
    rw [← structureOf_spec x]
    exact gauge_derivative F k a
  simp_rw [← hd]
  exact h

end TensoratorSpace

open TensoratorSpace

variable [IsAlgClosed k] [CharZero k] [F.Linear k]

/-- The set of monoidal comparisons on `F`, up to monoidal natural isomorphism,
is finite. The conclusion also covers functors admitting no tensorator. -/
theorem finite_tensorator_classes : Finite (Quotient (gaugeSetoid F)) := by
  have := finite_end k F
  have := finite_twoCochain k F
  refine finite_unit_orbits (v := fun x : TensoratorSpace F => x.val) (gaugeSetoid F)
    Subtype.val_injective (associativityForm F k) ?_ changeBasis changeBasis_one gauge_iff
    (fun x a => letI := structureOf x; d₁ F k a.asHom) (regular_changeBasis k) ?_
  · rintro ⟨_, m, rfl⟩
    exact tensorator_quadratic F k m
  · intro x z hz
    let := structureOf x
    rw [← structureOf_spec x, associativityForm_derivative] at hz
    obtain ⟨a, ha⟩ := twoCocycle_exact k F z hz
    exact ⟨End.of a, ha⟩

end CatLib.DavydovYetter
