/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:43:10 +08:00
-/
module

public import CatLib.TwoCategory.LocalEquivalence
public import CatLib.TwoCategory.Modules.Presentation
public import CatLib.TwoCategory.ChangeAlgebra
public import CatLib.TwoCategory.ReconstructionLemma
public import CatLib.TwoCategory.SplitHom
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # Reconstruction from the endomorphisms of a generator

A splitting of a separable algebra on `G` supplies an object `X` for which
`Hom(G,X)` is equivalent to the category of right modules over that algebra.
Together with local reconstruction and presentations of finite semisimple
module categories, this yields the biequivalence with `Mod(End(G))`.

See Douglas–Reutter, §1.4, and Décoppet, *Multifusion Categories and
Finite Semisimple 2-Categories*, §2.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
attribute [local instance] Comparison.action
universe w v u t

section Algebra
variable {B : Type u} [Bicategory.{w,v} B] {G : B} {A : Mon (G ⟶ G)}

/-- The internal endomorphism algebra of the splitting arrow is
the original algebra, with its specified multiplication and unit. -/
def SeparableSplitting.algebraIso (s : SeparableSplitting A.mon) :
    (s.adj.internalHom s.f).endAlgebra ≅ A := by
  refine Mon.mkIso s.splitting.ψ ?_ ?_
  · change (s.adj.internalHom s.f).endAlgebra.mon.one ≫ s.splitting.ψ.hom = A.mon.one
    rw [s.adj.endAlgebra_one]
    exact s.splitting.unit_ψ
  · rw [MonoidalCategory.tensorHom_def, Category.assoc]
    change (s.adj.internalHom s.f).endAlgebra.mon.mul ≫ s.splitting.ψ.hom =
      s.splitting.ψ.hom ▷ (s.f ≫ s.g) ≫ A.X ◁ s.splitting.ψ.hom ≫ A.mon.mul
    rw [s.adj.endAlgebra_mul]
    rw [s.adj.mul_eq]
    exact s.splitting.mul

variable (k : Type t) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- A splitting presents the module of arrows to its target as
right modules over the given algebra in the loops on `G`. -/
def SeparableSplitting.moduleEquivalence (s : SeparableSplitting A.mon) :
    ModuleEquivalence (G ⟶ G) (G ⟶ s.target) (RightModules A.X) := by
  letI := endRigid G
  letI (n : G ⟶ s.target) := s.adj.internalHom_eval_epi n
  exact (reconstructionOfEpiEval s.adj.internalHom
    (fun n => LocallyFiniteSemisimple.semisimple (k := k) n)).trans
      (rightModulesEquivalence (s.algebraIso (A := A)))

end Algebra

namespace Comparison
variable {B : Type u} [Bicategory.{w,max v w} B] {G : B} (k : Type t) [Field k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [IsAlgClosed k] [CharZero k]

section Local
variable [LocallyFiniteSemisimple k B] [HasAdjoints B]

/-- Every finite semisimple module over the loops on `G` is represented
when the source admits splittings of condensation monads. -/
theorem essentiallySurjective (G : B) (hc : IsCondensationComplete B)
    (M : ModCat.{w,max v w} k (G ⟶ G)) :
    ∃ X : B, Nonempty (Bicategory.Equivalence (obj G k X) M) := by
  let := endMultifusion k G
  obtain ⟨A, ha, ⟨e⟩⟩ := ModCat.exists_algebra_presentation k M
  obtain ⟨s⟩ := (hc.separable_iff_splits A.X).mp ha
  refine ⟨s.target, ⟨chain ?_ (reverse e)⟩⟩
  exact ModCat.ofModuleEquivalence (M := obj G k s.target) (N := ModCat.ofAlgebra k A ha)
    (SeparableSplitting.moduleEquivalence (A := A) k s)

/-- Reconstruction at a generator. The comparison is `Hom(G,−)` on
objects, postcomposition on arrows, and whiskering on 2-cells. -/
def reconstructionOfSplittings (h : Generates G) (hc : IsCondensationComplete B) :
    Biequivalence B (ModCat.{w,max v w} k (EndMonoidal G)) where
  functor := pseudofunctor G k
  isBiequivalence := ⟨locallyEquivalent k h, essentiallySurjective k G hc⟩

end Local

/-- A finite semisimple 2-category is biequivalent to modules over
the multifusion endomorphism category of any generator. -/
def reconstruction [FiniteSemisimple k B] (h : Generates G) :
    Biequivalence B (ModCat.{w,max v w} k (EndMonoidal G)) :=
  reconstructionOfSplittings k h (FiniteSemisimple.complete (k := k)).2

/-- In the connected case any simple object gives the comparison. -/
def reconstructionAtSimple [FiniteSemisimple k B] (h : Connected B) (G : B) [SimpleObject G] :
    Biequivalence B (ModCat.{w,max v w} k (EndMonoidal G)) :=
  reconstruction k (simple_generates k h G)

/-- Every finite semisimple 2-category is the module bicategory of a
multifusion category, which can be chosen to be its loops at a generator. -/
theorem exists_reconstruction (B : Type u) [Bicategory.{w,max v w} B]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FiniteSemisimple k B] :
    ∃ G : B, Generates G ∧ Nonempty (MultifusionCategory k (EndMonoidal G)) ∧
      Nonempty (Biequivalence B (ModCat.{w,max v w} k (EndMonoidal G))) := by
  obtain ⟨G, h, e⟩ := exists_multifusion_generator (B := B) k
  exact ⟨G, h, e, ⟨reconstruction k h⟩⟩

end Comparison
end CatLib.TwoCategory
