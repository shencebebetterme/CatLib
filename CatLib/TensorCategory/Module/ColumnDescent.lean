/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:48:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.ColumnFunctorsSemisimple
import all CatLib.TensorCategory.Module.MoritaFull

/-! # Descent from a column on a simple target

Suppose a module functor B into a semisimple module category has right
adjoint A. At a simple object x there are two possibilities. If A(x) is
zero, all functors applied to B(A(x)) vanish. Otherwise the counit at x is
epic by the triangle identity. This suffices to descend sections even when
the column detects only part of the source category.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open RightExactModuleFunctor
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    (P : Type w) [Category.{v} P] [Abelian P] [Linear k P] [MonoidalLeftAction C P]
    [LinearModuleCategory C P k] [FiniteAbelianCategory k P]
    {M : Type z} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    (ex : IsExactModuleAction C M)

local notation "EndM" => RightExactModuleFunctor C M M k
local notation "K" => moritaHom k P ex ex

/-- Postcomposition takes a pointwise epimorphism to a pointwise epimorphism
on the category of functors out of the test category. -/
theorem moritaHom_map_epi {F G : EndM} (f : F ⟶ G) [Epi f] : Epi ((K).map f) := by
  let := RightExactModuleFunctor.abelian k C P M
  apply epiOfPointwise
  intro H
  apply epiOfPointwise
  intro x
  let m := H.obj.toFunctor.obj x
  let := (evaluation_exact k M ex m).2
  exact (RightExactModuleFunctor.evaluation k C M m).map_epi f

variable {B : RightExactModuleFunctor C P M k} {A : RightExactModuleFunctor C M P k}
    (d : AdjunctionData B A) (ss : ∀ m : M, IsFiniteSemisimple m)

omit [LinearModuleCategory C P k] [FiniteAbelianCategory k P] in
include d ss ex in
private theorem detects_on_counit_source {F G L : EndM}
    (b : L ⟶ (precompose M A).obj ((precompose M B).obj F)) [Mono b]
    (t : L ⟶ G) (zero : (precompose M B).map t = 0) : t = 0 := by
  let := RightExactModuleFunctor.abelian k C M M
  let : PreservesFiniteColimits L.obj.toFunctor := L.property.1
  let : L.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ L.property.1
  let : A.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ A.property.1
  let : B.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ B.property.1
  let : F.obj.toFunctor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ F.property.1
  have onSimple (i : SimpleClass M) : t.hom.hom.app i.rep = 0 := by
    by_cases hz : IsZero (A.obj.toFunctor.obj i.rep)
    · let E := RightExactModuleFunctor.evaluation k C M i.rep
      let := (evaluation_exact k M ex i.rep).1
      let h : IsZero (E.obj L) := IsZero.of_mono (E.map b) (F.obj.toFunctor.map_isZero (B.obj.toFunctor.map_isZero hz))
      exact h.eq_zero_of_src _
    · let e : B.obj.toFunctor.obj (A.obj.toFunctor.obj i.rep) ⟶ i.rep := d.adj.counit.app i.rep
      have ep : Epi e := epi_of_nonzero_to_simple fun z => hz ((IsZero.iff_id_eq_zero _).mpr (by
        have eq := d.adj.right_triangle_components i.rep
        change d.adj.unit.app _ ≫ A.obj.toFunctor.map e = 𝟙 _ at eq
        simpa [z] using eq.symm))
      apply (cancel_epi (L.obj.toFunctor.map e)).mp
      rw [t.hom.hom.naturality e, comp_zero]
      have h : t.hom.hom.app (B.obj.toFunctor.obj (A.obj.toFunctor.obj i.rep)) = 0 :=
        congrArg (fun a => a.hom.hom.app (A.obj.toFunctor.obj i.rep)) zero
      rw [h, zero_comp]
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext x
  apply Semisimple.map_ext_simple L.obj.toFunctor (ss x)
  intro i a
  change L.obj.toFunctor.map a ≫ t.hom.hom.app x = _ ≫ 0
  rw [t.hom.hom.naturality, onSimple, zero_comp, comp_zero]

include d ss in
set_option maxHeartbeats 800000 in
/-- An epimorphism onto a simple endofunctor splits if its image after
testing is split and the simple target is nonzero somewhere on the test functor. -/
theorem splitEpi_of_column {F G : EndM} [Simple F] (f : G ⟶ F)
    (visible : ∃ x : P, ¬ IsZero (F.obj.toFunctor.obj (B.obj.toFunctor.obj x)))
    (split : IsSplitEpi ((K).map f)) : IsSplitEpi f := by
  let := RightExactModuleFunctor.abelian k C M M
  let := RightExactModuleFunctor.abelian k C P M
  let a := section_ ((K).map f)
  let p : (precompose M A).obj ((precompose M B).obj F) ⟶ F := (d.precomposeAdjunction M).counit.app F
  let g := (precompose M A).map (a.hom.hom.app B) ≫ (d.precomposeAdjunction M).counit.app G
  have ep : Epi p := epi_of_nonzero_to_simple fun z => by
    obtain ⟨x,hx⟩ := visible
    apply hx
    let y := B.obj.toFunctor.obj x
    let e := d.adj.counit.app y
    let : IsSplitEpi e := IsSplitEpi.mk' ⟨B.obj.toFunctor.map (d.adj.unit.app x), d.adj.left_triangle_components x⟩
    have h : F.obj.toFunctor.map e = 0 := by
      have t := congrArg (fun s => s.hom.hom.app y) z
      change 𝟙 _ ≫ F.obj.toFunctor.map e ≫ 𝟙 _ = 0 at t
      simpa only [Category.id_comp, Category.comp_id] using t
    exact IsZero.of_epi_eq_zero _ h
  have vanish : kernel.ι p ≫ g = 0 := by
    apply detects_on_counit_source k P ex d ss (kernel.ι p)
    rw [Functor.map_comp, descent_square d (F := F) (G := G) a.hom B, ← Category.assoc, ← Functor.map_comp,
      kernel.condition, Functor.map_zero, zero_comp]
  have fac : g ≫ f = p := by
    have h : a.hom.hom.app B ≫ (precompose M B).map f = 𝟙 _ :=
      congrArg (fun z => z.hom.hom.app B) (IsSplitEpi.id ((K).map f))
    have n := (d.precomposeAdjunction M).counit.naturality f
    change (precompose M A).map ((precompose M B).map f) ≫ p = (d.precomposeAdjunction M).counit.app G ≫ f at n
    dsimp only [g]
    rw [Category.assoc, ← n, ← Category.assoc, ← Functor.map_comp, h]
    exact ((precompose M A).map_id _ =≫ p).trans (Category.id_comp _)
  refine IsSplitEpi.mk' ⟨Abelian.epiDesc p g vanish, (cancel_epi p).mp ?_⟩
  rw [← Category.assoc, Abelian.comp_epiDesc, fac]
  exact (Category.comp_id p).symm

end CatLib.DualModuleCategory
