/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.ActionAlgebra
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.Gram

/-! # From a forced column to uniqueness of the lifted action

Given two lifts of a row, take the end algebra of a root in the first
lift and form its left modules in the second. A column equal to the
root vector produces an algebra map to the internal end of the second
root. The two carriers have the same multiplicities, so this is an
isomorphism and reconstruction gives a module equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Actions.Model
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

universe v
variable {C : Type*} [Category.{v} C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

section Root
variable {N : Type*} [Category.{v} N] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction C N] [LinearModuleCategory C N ℂ] [Fintype (SimpleClass N)]
    (sn : ∀ y : N, IsFiniteSemisimple y)
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))

include unit fusion sn in
/-- The action of any carrier with these multiplicities is the Gram matrix. -/
theorem leftGram_of_action (r : Model) (g : Fin r.rank ≃ SimpleClass N)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (r.triple.N c i j : ℤ)) (A : C) (obj : GoldenRatio.HasMultiplicities e r.profile A)
    (i j : Fin r.rank) :
    moduleActionMatrix ℂ A (g i) (g j) = r.leftGram i j := by
  let := SimpleClass.fintype ℂ C
  let u : (e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  rw [moduleActionMatrix_expand ℂ, ← e.sum_comp, Matrix.sum_apply, r.leftGram_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.smul_apply, obj v, r.product_of_action ℂ e u fusion sn g hg v i j]
  exact smul_eq_mul _ _

include unit sd fusion sn inn in
/-- The root internal end is isomorphic as an algebra to any separable
algebra with the specified multiplicities if the Gram test succeeds. -/
theorem internal_end_of_gram [FiniteAbelianCategory ℂ N]
    (r : Model) (g : Fin r.rank ≃ SimpleClass N)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (r.triple.N c i j : ℤ)) (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : GoldenRatio.HasMultiplicities e r.profile A.X) (force : r.ForcesRoot) :
    Nonempty (A ≅ fusionEnd (C := C) ℂ (g r.root).rep) := by
  let u : (e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  let n := g r.root
  have conn : Module.finrank ℂ (𝟙_ C ⟶ A.X) = 1 :=
    (Linear.homCongr ℂ u.symm (Iso.refl _)).finrank_eq.trans ((obj 0).trans r.profile_unit)
  have diag := (r.diagonal_iff_action ℂ e u sd fusion sn inn n).mpr ⟨g, rfl, hg⟩
  let h := fusionWitness (C := C) ℂ n.rep n.rep
  obtain ⟨t⟩ := internal_end_iso e sn n h A.X (fun i => (diag i).trans (obj i).symm)
  obtain ⟨a⟩ := r.action_on_root sn g A sep (r.leftGram_of_action e unit fusion sn g hg _ obj)
    force
  exact internal_end_iso_of_action A sep conn h t.symm

end Root

include unit sd fusion in
/-- A root column forced by the Gram entries proves uniqueness of the
separable multiplication up to algebra isomorphism. -/
theorem algebra_iso_of_gram (r : Model) (A B : Mon C) (sa : IsSeparableAlgebraObject A.X)
    (sb : IsSeparableAlgebraObject B.X) (oa : GoldenRatio.HasMultiplicities e r.profile A.X)
    (ob : GoldenRatio.HasMultiplicities e r.profile B.X) (force : r.ForcesRoot) :
    Nonempty (A ≅ B) := by
  let := RightModules.finiteAbelian ℂ B
  let := SimpleClass.fintype ℂ (RightModules B.X)
  let u : (e 0).rep ≅ 𝟙_ C :=
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  have conn : Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 :=
    (Linear.homCongr ℂ u.symm (Iso.refl _)).finrank_eq.trans ((ob 0).trans r.profile_unit)
  let sn := RightModules.semisimple_of_fusion ℂ sb
  let inn := RightModules.indecomposable_of_separable_of_finrank_one ℂ B.X sb conn
  obtain ⟨g, hg⟩ := r.action_of_algebra ℂ e u sd fusion B sb ob
  obtain ⟨a⟩ := r.internal_end_of_gram e unit sd fusion sn inn g hg A sa oa force
  obtain ⟨b⟩ := r.internal_end_of_gram e unit sd fusion sn inn g hg B sb ob force
  exact ⟨a ≪≫ b.symm⟩

variable {M N : Type*}
    [Category.{v} M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]
    [Category.{v} N] [Abelian N] [Linear ℂ N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N ℂ] [Fintype (SimpleClass N)]
    (sm : ∀ x : M, IsFiniteSemisimple x) (sn : ∀ y : N, IsFiniteSemisimple y)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))

include unit sd fusion sm sn im inn in
/-- Whenever this finite Gram test succeeds, every pair of lifts of the
given labeled action is equivalent as module categories. -/
theorem unique_of_gram (r : Model) (f : Fin r.rank ≃ SimpleClass M)
    (hf : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (f i) (f j) =
      (r.triple.N c i j : ℤ))
    (g : Fin r.rank ≃ SimpleClass N)
    (hg : ∀ c i j, moduleActionMatrix ℂ (e (generator c)).rep (g i) (g j) =
      (r.triple.N c i j : ℤ)) (force : r.ForcesRoot) :
    Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨A, sa, _, oa, E, _⟩ := r.presentation_of_lift e unit sd fusion sm im f hf
  obtain ⟨B, sb, _, ob, D, _⟩ := r.presentation_of_lift e unit sd fusion sn inn g hg
  obtain ⟨t⟩ := r.algebra_iso_of_gram e unit sd fusion A B sa sb oa ob force
  exact ⟨(E.trans (TwoCategory.rightModulesEquivalence t)).trans D.inverse⟩

end CatLib.MoritaClassification.Actions.Model
