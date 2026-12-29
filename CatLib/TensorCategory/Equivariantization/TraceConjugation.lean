/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:03:52 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Fusion
public import CatLib.TensorCategory.Deequivariantization.Translation
public import CatLib.TensorCategory.Pivotal.SimpleDimension

/-! # The action on quantum traces before equivariantization

The group acts by conjugation on all maps between equivariant carriers.
The cups and caps are equivariant, hence conjugating a map into the double
dual preserves its scalar left trace.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace CatLib.EquivariantObject
open CategoricalGroupAction FusionCenter
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [TensorGroupAction k G C]

omit [IsAlgClosed k] in
/-- A group element preserves the scalar quantum trace of every map, including
maps which do not intertwine the given actions. -/
theorem quantumDimension_translate (g : G) (X : EquivariantObject G C)
    (f : X.obj ⟶ (doubleDual C).obj X.obj) :
    quantumDimension k (translate g X ((doubleDual _).obj X) f) = quantumDimension k f := by
  let D := (Xᘁ : EquivariantObject G C)
  let DD := (Dᘁ : EquivariantObject G C)
  let I := 𝟙_ (EquivariantObject G C)
  let t := leftQuantumTrace f
  have scalar : translate g I I t.asHom = t.asHom := by
    let d := quantumDimension k f
    have h : t.asHom = d • 𝟙 (𝟙_ C) := congrArg End.asHom
      ((TensorCategory.unitEndEquiv (k := k) (C := C)).apply_symm_apply t).symm
    rw [h]
    exact translate_hom g (d • 𝟙 I)
  let cup := η_ X D
  let cap := ε_ D DD
  change translate g I I (cup.hom ≫ (f ▷ D.obj) ≫ cap.hom) = _ at scalar
  rw [← tensorHom_id] at scalar
  rw [translate_comp g I (X ⊗ D) I, translate_comp g (X ⊗ D) (DD ⊗ D) I,
    translate_hom g cup, translate_hom g cap, translate_tensor g X DD D D,
    show translate g D D (𝟙 D.obj) = 𝟙 D.obj from translate_hom g (𝟙 D),
    tensorHom_id] at scalar
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (End.ext scalar)

end CatLib.EquivariantObject
