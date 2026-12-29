/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:25:42 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SymmetricTensorDefect
import CatLib.TensorCategory.SimpleGroup.Properties
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Faithfulness on the invertible simples of a braided pointed category

The scalar defect of a natural isomorphism between two braided tensor
functors is symmetric. Over an algebraically closed field it can be
removed by rescaling the isomorphism on each simple object (EGNO 8.4.12).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

set_option backward.isDefEq.respectTransparency false

section Defect
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [Preadditive D] [Linear k D] {F H : C ⥤ D} [F.Braided] [H.Braided]
    {e : F ≅ H} {X Y : C} {a : kˣ}

/-- The braiding interchanges the two inputs of a tensor defect. -/
theorem TensorDefect.braided_symm (h : TensorDefect e X Y a) : TensorDefect e Y X a := by
  unfold TensorDefect at *
  apply (cancel_epi (β_ (F.obj X) (F.obj Y)).hom).mp
  rw [← Functor.LaxBraided.braided_assoc, e.hom.naturality, ← Category.assoc, h,
    Linear.smul_comp, Category.assoc, Functor.LaxBraided.braided, ← Category.assoc,
    BraidedCategory.braiding_naturality, Category.assoc, Linear.comp_smul]

end Defect

/-- The isomorphism class of a linear braided tensor functor from a pointed
fusion category is determined by its values on the simple objects. -/
theorem exists_monoidalIso_of_braided_simpleIso (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [PointedFusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D] (F H : C ⥤ D)
    [F.Additive] [F.Linear k] [F.Braided] [H.Additive] [H.Linear k] [H.Braided]
    (simpleIso : ∀ i : SimpleClass C, Nonempty (F.obj i.rep ≅ H.obj i.rep)) :
    ∃ f : F ≅ H, f.hom.IsMonoidal := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let pt := (inferInstance : PointedTensorCategory k C).pointed
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let e := Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k) ss F H
    (fun i => (simpleIso i).some)
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  have hx := pt.isGroupOfSimples
  obtain ⟨j,hj,cocycle⟩ := hx.tensorDefects k e
  apply hx.monoidal_of_symmetric k e hj cocycle
  intro a b
  have inv (t) := pt _ (hx.simple t)
  exact (hj a b).braided_symm.scalar_unique (hj b a)
    (let := (((inv b).tensor (inv a)).map H).simple
     id_nonzero _)

end CatLib
