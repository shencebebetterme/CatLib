/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.CStar.Defs.
-/
module
public import CatLib.FusionCategory.Unitarity.CStar.Defs
public import CatLib.FusionCategory.Unitarity.Linear
public import CatLib.TensorCategory.FrobeniusPerron
public import CatLib.TensorCategory.UnitaryEquivalence

@[expose] public section
open CatLib
/-! # C*-categories: the definitions of the unitary toolkit -/

universe v u v₂ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

section Star

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D] [DaggerLinear D]

/-- With the dagger as star, the endomorphisms of an object form a star-ring. This is not a global
instance; a file that uses it writes
`attribute [local instance] CatLib.DaggerCategory.starRingEnd`. -/
@[reducible] def DaggerCategory.starRingEnd (Y : D) : StarRing (End Y) where
  star f := End.of (dagger (C := D) (X := Y) (Y := Y) f.asHom)
  star_involutive f := End.ext (dagger_dagger (C := D) (X := Y) (Y := Y) f.asHom)
  star_mul f g := End.ext (dagger_comp (C := D) (X := Y) (Y := Y) (Z := Y) g.asHom f.asHom)
  star_add f g := End.ext (DaggerLinear.add (C := D) (X := Y) (Y := Y) f.asHom g.asHom)

attribute [local instance] DaggerCategory.starRingEnd

theorem DaggerCategory.star_end_eq {Y : D} (f : End Y) :
    (star f).asHom = dagger (C := D) (X := Y) (Y := Y) f.asHom := rfl

theorem DaggerCategory.starModuleEnd (Y : D) : StarModule ℂ (End Y) :=
  ⟨fun c f => End.ext (DaggerLinear.smul (C := D) c (X := Y) (Y := Y) f.asHom)⟩

/-- The trace of an endomorphism `x` of `Y` acting on the morphisms from `S` to `Y` by
composition, `u ↦ u ≫ x`, as a linear functional of `x`. -/
noncomputable def homTrace (S Y : D) : End Y →ₗ[ℂ] ℂ where
  toFun x := LinearMap.trace ℂ (S ⟶ Y) (Linear.rightComp ℂ S x.asHom)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext u
    exact Preadditive.comp_add _ _ _ u x.asHom y.asHom
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext u
    exact Linear.comp_smul _ _ _ u c x.asHom

/-- The weighted trace on the endomorphisms of `Y`: the sum over the classes `i` of simple
objects of `w i` times the trace of the action on the morphisms from the chosen object of `i`
to `Y`. -/
noncomputable def wTrace (w : SimpleClass D → ℝ) (Y : D) : End Y →ₗ[ℂ] ℂ :=
  ∑ᶠ i : SimpleClass D, (w i : ℂ) • homTrace i.rep Y

end Star

section Fusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The Frobenius–Perron trace on the endomorphisms of an object of a fusion category: the
weighted trace in which a simple object has its Frobenius–Perron dimension as weight. -/
noncomputable def fpTrace (Y : C) : End Y →ₗ[ℂ] ℂ :=
  wTrace (fun i => FPdim i.rep) Y

variable (C) {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M]

end Fusion

end CatLib.TensorCategory
