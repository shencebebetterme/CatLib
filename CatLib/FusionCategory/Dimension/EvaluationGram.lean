/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:40:30 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Mixed
public import CatLib.TensorCategory.Module.RankOneYoneda

/-! # The Gram matrix of evaluation on a module category

Evaluation at m of the simple module endofunctors gives an integral
matrix with rows indexed by the simples of the module category. Its
row Gram is the action matrix of the internal end of m. The proof uses
the rank-one endofunctor corepresenting evaluation.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

universe u v w
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ] [FiniteAbelianCategory ℂ M]
    [Nonempty (SimpleClass M)] (sm : ∀ m : M, IsFiniteSemisimple m)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))

local notation "D" => DualModuleCategory C M ℂ

include sm im in
theorem evaluation_gram (m : M) {A : C} (h : ModuleInternalHom C m m A)
    [Fintype (SimpleClass D)] (i j : SimpleClass M) :
    ∑ s : SimpleClass D, Module.finrank ℂ (i.rep ⟶ s.rep.unmop.obj.toFunctor.obj m) *
      Module.finrank ℂ (j.rep ⟶ s.rep.unmop.obj.toFunctor.obj m) =
    Module.finrank ℂ (i.rep ⟶ A ⊙ₗ j.rep) := by
  let := fusion ℂ sm im
  let := (fusion ℂ sm im).rigid
  let ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple sm _
  let d := orbitRightAdjointData ℂ ex m
  let R := rankOne d.1 j.rep
  let F := actionRight D m
  let : F.Additive := { map_add := rfl }
  let z : F.obj R ≅ A ⊙ₗ j.rep :=
    (actionRight C j.rep).mapIso ((orbitRightInternalHom d.2 m).uniqueUpToIso h)
  have lin (s : D) : Module.finrank ℂ (R ⟶ s) = Module.finrank ℂ (j.rep ⟶ F.obj s) := by
    let q := rankOneHomEquiv d.2 j.rep s
    let b := rankOneHomEquiv d.2 j.rep R (𝟙 R)
    have val (x : R ⟶ s) : q x = b ≫ x.unmop.hom.hom.app m := by
      exact (congrArg q (Category.id_comp x).symm).trans
        (rankOneHomEquiv_naturality d.2 j.rep (𝟙 R) x)
    let a : (R ⟶ s) ≃ₗ[ℂ] (j.rep ⟶ F.obj s) := {
      toEquiv := q
      map_add' x y := by
        change q (x + y) = q x + q y
        rw [val,val,val]
        exact Preadditive.comp_add _ _ _ _ _ _
      map_smul' c x := by
        change q (c • x) = c • q x
        rw [val,val]
        exact Linear.comp_smul _ _ _ _ c (x.unmop.hom.hom.app m) }
    exact a.finrank_eq
  rw [← (Linear.homCongr ℂ (Iso.refl i.rep) z).finrank_eq,
    (IsMultifusionCategory.semisimple (k := ℂ) R).finrank_map_sum ℂ F]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [simple_hom_finrank_swap ℂ s.rep R,lin]
  exact Nat.mul_comm ..

end CatLib.DualModuleCategory
