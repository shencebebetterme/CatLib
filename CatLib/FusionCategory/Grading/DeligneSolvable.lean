/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:56:03 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SolvableProducts
public import CatLib.FusionCategory.Grading.WeakSubquotients
public import CatLib.FusionCategory.DeligneMatrixFunctor
public import CatLib.FusionCategory.Resize
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion
public import CatLib.CategoryTheory.Semisimple.DeligneEquivalence

/-! # Solvability for any monoidal Deligne realization

The matrix product admits an extension from pure pairs. Matching the
simple pairs proves this extension an equivalence even when the given
Deligne product lives in different universes. This transfers EGNO 9.8.4–5
to any given product as in quantum-topology R159.
-/

public section
namespace CatLib.TensorCategory.IsDeligneProduct
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
universe u v
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {T : C × D ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T)
include hT

section
variable {A B P : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} P]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k P]
    (a : A ≌ C) (b : B ≌ D) (p : E ≌ P)
    [a.functor.Monoidal] [b.functor.Monoidal] [p.functor.Monoidal]
    [a.functor.Additive] [b.functor.Additive] [p.functor.Additive]
    [a.functor.Linear k] [b.functor.Linear k] [p.functor.Linear k]

include a b p
/-- The matrix product of two standard models is tensor equivalent to
any standard model of a chosen Deligne product. -/
theorem matrix_equivalence :
    ∃ e : FusionProduct k A B ≌ P, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let F := a.functor.prod b.functor ⋙ T ⋙ p.functor
  let (Y : B) : (Prod.sectL A Y ⋙ F).Additive := by
    refine ⟨fun {X X'} {f g} => ?_⟩
    obtain ⟨e,h⟩ := hT.exists_homEquiv (a.functor.obj X) (a.functor.obj X') (b.functor.obj Y) (b.functor.obj Y)
    simp only [F,Functor.comp_map, Prod.sectL_map, Functor.prod_map, Functor.map_add]
    rw [map_add_left_of_tmul e.toLinearMap h, Functor.map_add]
  let (Y : B) : (Prod.sectL A Y ⋙ F).Linear k := by
    refine ⟨fun {X X'} f r => ?_⟩
    obtain ⟨e,h⟩ := hT.exists_homEquiv (a.functor.obj X) (a.functor.obj X') (b.functor.obj Y) (b.functor.obj Y)
    simp only [F,Functor.comp_map, Prod.sectL_map, Functor.prod_map, Functor.map_smul]
    rw [map_smul_left_of_tmul e.toLinearMap h, Functor.map_smul]
  let (X : A) : (Prod.sectR X B ⋙ F).Additive := by
    refine ⟨fun {Y Y'} {f g} => ?_⟩
    obtain ⟨e,h⟩ := hT.exists_homEquiv (a.functor.obj X) (a.functor.obj X) (b.functor.obj Y) (b.functor.obj Y')
    simp only [F,Functor.comp_map, Prod.sectR_map, Functor.prod_map, Functor.map_add]
    rw [map_add_right_of_tmul e.toLinearMap h, Functor.map_add]
  let (X : A) : (Prod.sectR X B ⋙ F).Linear k := by
    refine ⟨fun {Y Y'} f r => ?_⟩
    obtain ⟨e,h⟩ := hT.exists_homEquiv (a.functor.obj X) (a.functor.obj X) (b.functor.obj Y) (b.functor.obj Y')
    simp only [F,Functor.comp_map, Prod.sectR_map, Functor.prod_map, Functor.map_smul]
    rw [map_smul_right_of_tmul e.toLinearMap h, Functor.map_smul]
  obtain ⟨G,_,_,_,i,_⟩ := exists_monoidal_of_pairs k F
  let := AdmitsFusion.ofExisting k C
  let := AdmitsFusion.ofExisting k D
  let x := labelEquiv k A
  let y := labelEquiv k B
  let l := DeligneTensorProduct.simpleEquiv x y (split_of_isAlgClosed A k) (split_of_isAlgClosed B k)
    (IsMultifusionCategory.semisimple k) (IsMultifusionCategory.semisimple k) (ofFusion k A B)
  let m := (Equiv.prodCongr (x.trans (SimpleClass.equivOfEquivalence a))
    (y.trans (SimpleClass.equivOfEquivalence b))).trans (hT.simpleEquiv.trans (SimpleClass.equivOfEquivalence p))
  have g : G.IsEquivalence := by
    refine SimpleClass.isEquivalence_of_simpleEquiv G (l.symm.trans m) ?_
      (split_of_isAlgClosed P k) (IsMultifusionCategory.semisimple k) (IsMultifusionCategory.semisimple k)
    intro z
    let t := l.symm z
    let q := (SimpleClass.mapEquivalence a.functor (x t.1), SimpleClass.mapEquivalence b.functor (y t.2))
    exact G.mapIso (eqToIso (congrArg SimpleClass.rep (l.apply_symm_apply z).symm) ≪≫
      DeligneTensorProduct.simpleEquivRepIso x y (split_of_isAlgClosed A k) (split_of_isAlgClosed B k)
        (IsMultifusionCategory.semisimple k) (IsMultifusionCategory.semisimple k) (ofFusion k A B) t) ≪≫
      i.app _ ≪≫ p.functor.mapIso (T.mapIso ((SimpleClass.mapRepIso a.functor (x t.1)).symm.prod
        (SimpleClass.mapRepIso b.functor (y t.2)).symm) ≪≫ (hT.simpleEquivRepIso q).symm) ≪≫
      (SimpleClass.mapRepIso p.functor (hT.simpleEquiv q)).symm
  exact ⟨G.asEquivalence, inferInstanceAs (G.Linear k), ⟨inferInstanceAs G.Monoidal⟩⟩

end

/-- Compatible center comparisons with a matrix product and its factors. -/
theorem matrix_centers :
    ∃ (A B : Type (u+1)) (_ : Category.{u} A) (_ : Category.{u} B)
      (_ : FusionCategory k A) (_ : FusionCategory k B),
      HaveEquivalentCenters k A C ∧ HaveEquivalentCenters k B D ∧
      HaveEquivalentCenters k E (FusionProduct k A B) := by
  obtain ⟨A,_,_,a,_,⟨_⟩⟩ := FusionCategory.exists_standard_model k C
  obtain ⟨B,_,_,b,_,⟨_⟩⟩ := FusionCategory.exists_standard_model k D
  obtain ⟨P,_,_,p,_,⟨_⟩⟩ := FusionCategory.exists_standard_model k E
  let := Functor.additive_of_preserves_binary_products a.functor
  let := Functor.additive_of_preserves_binary_products b.functor
  let := Functor.additive_of_preserves_binary_products p.functor
  let := Functor.additive_of_preserves_binary_products a.symm.functor
  let := Functor.additive_of_preserves_binary_products b.symm.functor
  let : a.symm.functor.Monoidal := a.inverseMonoidal
  let : b.symm.functor.Monoidal := b.inverseMonoidal
  let : a.symm.functor.Linear k := Equivalence.inverseLinear (R := k) a
  let : b.symm.functor.Linear k := Equivalence.inverseLinear (R := k) b
  obtain ⟨g,_,⟨_⟩⟩ := hT.matrix_equivalence a.symm b.symm p
  exact ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,
    (HaveEquivalentCenters.ofTensorEquivalence a).symm,
    (HaveEquivalentCenters.ofTensorEquivalence b).symm,
    (HaveEquivalentCenters.ofTensorEquivalence p).trans
      (HaveEquivalentCenters.ofTensorEquivalence g).symm⟩

variable [CharZero k]

/-- Closure of weakly group-theoretical fusion categories under any
monoidal realization of their Deligne product. -/
theorem weaklyGroupTheoretical (c : IsWeaklyGroupTheoreticalFusion k C)
    (d : IsWeaklyGroupTheoreticalFusion k D) : IsWeaklyGroupTheoreticalFusion k E := by
  obtain ⟨A,B,_,_,_,_,a,b,e⟩ := hT.matrix_centers
  exact e.weaklyGroupTheoretical ((a.weaklyGroupTheoretical c).deligne (b.weaklyGroupTheoretical d))

/-- Closure of solvable fusion categories under any monoidal realization
of their Deligne product. -/
theorem solvable (c : IsSolvableFusion k C) (d : IsSolvableFusion k D) : IsSolvableFusion k E := by
  obtain ⟨A,B,_,_,_,_,a,b,e⟩ := hT.matrix_centers
  exact e.solvable ((a.solvable c).deligne (b.solvable d))

end CatLib.TensorCategory.IsDeligneProduct
