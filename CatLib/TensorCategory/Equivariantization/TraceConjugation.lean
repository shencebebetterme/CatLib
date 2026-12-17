/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:03:52 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Fusion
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

/-- Conjugation by the specified equivariance isomorphisms acts on the whole carrier Hom space. -/
def conjugateCarrier (g : G) (X Y : EquivariantObject G C) (f : X.obj ⟶ Y.obj) : X.obj ⟶ Y.obj :=
  (X.u g).inv ≫ (act C g).map f ≫ (Y.u g).hom

theorem conjugateCarrier_comp (g : G) (X Y Z : EquivariantObject G C)
    (f : X.obj ⟶ Y.obj) (a : Y.obj ⟶ Z.obj) :
    conjugateCarrier g X Z (f ≫ a) = conjugateCarrier g X Y f ≫ conjugateCarrier g Y Z a := by
  simp [conjugateCarrier]

theorem conjugateCarrier_fixed (g : G) {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    conjugateCarrier g X Y f.hom = f.hom := by
  rw [conjugateCarrier, ← f.comm g, Iso.inv_hom_id_assoc]

theorem conjugateCarrier_surjective (g : G) (X Y : EquivariantObject G C) :
    Function.Surjective (conjugateCarrier g X Y) := by
  intro f
  refine ⟨(act C g).preimage ((X.u g).hom ≫ f ≫ (Y.u g).inv), ?_⟩
  rw [conjugateCarrier, Functor.map_preimage]
  simp

section Monoidal
variable [MonoidalCategory C] [MonoidalGroupAction G C]

theorem conjugateCarrier_tensor (g : G) (X Y A B : EquivariantObject G C)
    (f : X.obj ⟶ Y.obj) (a : A.obj ⟶ B.obj) :
    conjugateCarrier g (X ⊗ A) (Y ⊗ B) (f ⊗ₘ a) =
      conjugateCarrier g X Y f ⊗ₘ conjugateCarrier g A B a := by
  let F := act C g
  change (((X.u g).inv ⊗ₘ (A.u g).inv) ≫ μ F _ _) ≫ F.map (f ⊗ₘ a) ≫
    δ F _ _ ≫ ((Y.u g).hom ⊗ₘ (B.u g).hom) = _
  simp only [Category.assoc, ← μ_natural_assoc, μ_δ_assoc, tensorHom_comp_tensorHom, conjugateCarrier]
  rfl

end Monoidal

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [TensorGroupAction k G C]

omit [IsAlgClosed k] in
/-- A group element preserves the scalar quantum trace of every map, including
maps which do not intertwine the given actions. -/
theorem quantumDimension_conjugateCarrier (g : G) (X : EquivariantObject G C)
    (f : X.obj ⟶ (doubleDual C).obj X.obj) :
    quantumDimension k (conjugateCarrier g X ((doubleDual _).obj X) f) = quantumDimension k f := by
  let D := (Xᘁ : EquivariantObject G C)
  let DD := (Dᘁ : EquivariantObject G C)
  let I := 𝟙_ (EquivariantObject G C)
  let t := leftQuantumTrace f
  have scalar : conjugateCarrier g I I t.asHom = t.asHom := by
    let d := quantumDimension k f
    have h : t.asHom = d • 𝟙 (𝟙_ C) := congrArg End.asHom
      ((TensorCategory.unitEndEquiv (k := k) (C := C)).apply_symm_apply t).symm
    rw [h]
    exact conjugateCarrier_fixed g (d • 𝟙 I)
  let cup := η_ X D
  let cap := ε_ D DD
  change conjugateCarrier g I I (cup.hom ≫ (f ▷ D.obj) ≫ cap.hom) = _ at scalar
  rw [← tensorHom_id] at scalar
  rw [conjugateCarrier_comp g I (X ⊗ D) I, conjugateCarrier_comp g (X ⊗ D) (DD ⊗ D) I,
    conjugateCarrier_fixed g cup, conjugateCarrier_fixed g cap, conjugateCarrier_tensor g X DD D D,
    show conjugateCarrier g D D (𝟙 D.obj) = 𝟙 D.obj from conjugateCarrier_fixed g (𝟙 D),
    tensorHom_id] at scalar
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (End.ext scalar)

end CatLib.EquivariantObject
