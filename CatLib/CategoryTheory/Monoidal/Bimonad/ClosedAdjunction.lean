/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:25:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.HopfAdjunction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Closed

/-! # Hopf operators and preservation of internal Homs -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open Functor.LaxMonoidal Functor.Monoidal
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal]

namespace Adjunction

def leftMap (M : D) : tensorRight (U.obj M) ⋙ F ⟶ F ⋙ tensorRight M where
  app X := left a X M
  naturality X Y f := by
    change F.map (f ▷ U.obj M) ≫ δ F Y _ ≫ F.obj Y ◁ a.counit.app M =
      (δ F X _ ≫ F.obj X ◁ a.counit.app M) ≫ F.map f ▷ M
    erw [← δ_natural_left_assoc,Category.assoc,whisker_exchange]

section
variable {M : D} {K : C ⥤ C} {J : D ⥤ D}
  (c : tensorRight (U.obj M) ⊣ K) (b : tensorRight M ⊣ J)

def leftComparison (N : D) : U.obj (J.obj N) ⟶ K.obj (U.obj N) :=
  c.homEquiv _ _ (μ U (J.obj N) M ≫ U.map (b.counit.app N))

theorem left_mate (N : D) :
    (conjugateEquiv (a.comp b) (c.comp a) (leftMap a M)).app N = leftComparison c b N := by
  apply (c.homEquiv _ _).symm.injective
  erw [leftComparison,Equiv.symm_apply_apply]
  apply (a.homEquiv _ _).symm.injective
  have e := conjugateEquiv_counit (a.comp b) (c.comp a) (leftMap a M) N
  rw [Adjunction.comp_counit_app,Adjunction.comp_counit_app] at e
  simp only [Adjunction.homEquiv_counit,Functor.map_comp,Category.assoc]
  simp only [Functor.comp_map] at e
  erw [e]
  change (δ F _ _ ≫ F.obj _ ◁ a.counit.app M) ≫
      a.counit.app (J.obj N) ▷ M ≫ b.counit.app N =
    F.map (μ U (J.obj N) M) ≫ F.map (U.map (b.counit.app N)) ≫ a.counit.app N
  erw [a.counit_naturality (b.counit.app N),
    ← Category.assoc (F.map (μ U _ _)),a.map_μ_comp_counit_app_tensor (J.obj N) M]
  simp only [Category.assoc,tensorHom_def']
  rfl

theorem left_hopf_iff :
    (∀ X, IsIso (left a X M)) ↔ ∀ N, IsIso (leftComparison c b N) := by
  simp_rw [← left_mate a c b]
  constructor
  · intro h N
    have hi (X : C) : IsIso ((leftMap a M).app X) := h X
    have : IsIso (leftMap a M) := NatIso.isIso_of_isIso_app _
    infer_instance
  · intro h X
    have : IsIso (conjugateEquiv (a.comp b) (c.comp a) (leftMap a M)) :=
      NatIso.isIso_of_isIso_app _
    have := conjugateEquiv_of_iso (a.comp b) (c.comp a) (leftMap a M)
    exact inferInstanceAs (IsIso ((leftMap a M).app X))

end

theorem left_preserves_iff (T : Monad C) [IsBimonad T]
    {K : C → C ⥤ C} (c : ∀ X, tensorRight X ⊣ K X) :
    LeftFusionInvertible T ↔ ∀ M : T.Algebra, ∃ (J : T.Algebra ⥤ T.Algebra)
      (b : tensorRight M ⊣ J), ∀ N, IsIso (leftComparison (U := T.forget) (c M.A) b N) := by
  constructor
  · intro h M
    refine ⟨_, leftClosed T c h M,(left_hopf_iff T.adj (M := M) (c M.A) _).mp ?_⟩
    intro X
    rw [free_left]
    exact (leftFusion_iff T).mp h X M
  · intro h
    apply (leftFusion_iff T).mpr
    intro X M
    obtain ⟨J,b,hb⟩ := h M
    rw [← free_left]
    exact (left_hopf_iff T.adj (M := M) (c M.A) b).mpr hb X

def rightMap (M : D) : tensorLeft (U.obj M) ⋙ F ⟶ F ⋙ tensorLeft M where
  app X := right a M X
  naturality X Y f := by
    change F.map (U.obj M ◁ f) ≫ δ F _ Y ≫ a.counit.app M ▷ F.obj Y =
      (δ F _ X ≫ a.counit.app M ▷ F.obj X) ≫ M ◁ F.map f
    erw [← δ_natural_right_assoc,Category.assoc,whisker_exchange]
    rfl

section
variable {M : D} {K : C ⥤ C} {J : D ⥤ D}
  (c : tensorLeft (U.obj M) ⊣ K) (b : tensorLeft M ⊣ J)

def rightComparison (N : D) : U.obj (J.obj N) ⟶ K.obj (U.obj N) :=
  c.homEquiv _ _ (μ U M (J.obj N) ≫ U.map (b.counit.app N))

theorem right_mate (N : D) :
    (conjugateEquiv (a.comp b) (c.comp a) (rightMap a M)).app N = rightComparison c b N := by
  apply (c.homEquiv _ _).symm.injective
  erw [rightComparison,Equiv.symm_apply_apply]
  apply (a.homEquiv _ _).symm.injective
  have e := conjugateEquiv_counit (a.comp b) (c.comp a) (rightMap a M) N
  rw [Adjunction.comp_counit_app,Adjunction.comp_counit_app] at e
  simp only [Adjunction.homEquiv_counit,Functor.map_comp,Category.assoc]
  simp only [Functor.comp_map] at e
  erw [e]
  change (δ F _ _ ≫ a.counit.app M ▷ F.obj _) ≫
      M ◁ a.counit.app (J.obj N) ≫ b.counit.app N =
    F.map (μ U M (J.obj N)) ≫ F.map (U.map (b.counit.app N)) ≫ a.counit.app N
  erw [a.counit_naturality (b.counit.app N),
    ← Category.assoc (F.map (μ U _ _)),a.map_μ_comp_counit_app_tensor M (J.obj N)]
  simp only [Category.assoc,tensorHom_def]
  rfl

theorem right_hopf_iff :
    (∀ X, IsIso (right a M X)) ↔ ∀ N, IsIso (rightComparison c b N) := by
  simp_rw [← right_mate a c b]
  constructor
  · intro h N
    have hi (X : C) : IsIso ((rightMap a M).app X) := h X
    have : IsIso (rightMap a M) := NatIso.isIso_of_isIso_app _
    infer_instance
  · intro h X
    have : IsIso (conjugateEquiv (a.comp b) (c.comp a) (rightMap a M)) :=
      NatIso.isIso_of_isIso_app _
    have := conjugateEquiv_of_iso (a.comp b) (c.comp a) (rightMap a M)
    exact inferInstanceAs (IsIso ((rightMap a M).app X))

end

theorem right_preserves_iff (T : Monad C) [IsBimonad T]
    {K : C → C ⥤ C} (c : ∀ X, tensorLeft X ⊣ K X) :
    RightFusionInvertible T ↔ ∀ M : T.Algebra, ∃ (J : T.Algebra ⥤ T.Algebra)
      (b : tensorLeft M ⊣ J), ∀ N, IsIso (rightComparison (U := T.forget) (c M.A) b N) := by
  constructor
  · intro h M
    refine ⟨_, rightClosed T c h M,(right_hopf_iff T.adj (M := M) (c M.A) _).mp ?_⟩
    intro X
    rw [free_right]
    exact (rightFusion_iff T).mp h M X
  · intro h
    apply (rightFusion_iff T).mpr
    intro M X
    obtain ⟨J,b,hb⟩ := h M
    rw [← free_right]
    exact (right_hopf_iff T.adj (M := M) (c M.A) b).mpr hb X

end Adjunction
end CatLib.Bimonad
