/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:48:44 +08:00
-/
module

public import CatLib.Modular.WZW.AlcoveSelfExtension
public import CatLib.Modular.WZW.CharacterSeparation
public import CatLib.Modular.WZW.LongestLoop
public import CatLib.Modular.WZW.TripleEdgeAction
public import CatLib.CategoryTheory.Abelian.SeparatedExtensions

/-! # Complete reducibility within the level bound

Central loops separate different alcove labels. The highest-line argument
splits self-extensions. Together these give complete reducibility for all
type-one modules whose simple factors lie in the alcove, including tensor
products whose two levels add to at most the prescribed level.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ}

theorem Weight.extension_split (a b : Weight t k) {X : t.TypeOneModules k}
    (i : b.integrableModule ⟶ X) (p : X ⟶ a.integrableModule) (z : i ≫ p = 0)
    (h : (ShortComplex.mk i p z).ShortExact) : IsSplitEpi p := by
  by_cases he : a = b
  · subst b
    exact a.selfExtension_split h
  obtain ⟨c,hc⟩ := exists_character_ne he
  let e := t.longestAction k
  exact splitEpi_of_distinct_scalars h (e.loop c.integrableModule)
    (e.loop_integrable a c) (e.loop_integrable b c) hc

namespace DynkinType
variable {X : t.TypeOneModules k}

/-- Complete reducibility before projecting to the trace quotient. -/
theorem decomposition_of_alcove_factors
    (h : HasFiniteLength.FactorsIn (Weight.integrableModule (t := t) (k := k)) X) :
    ∃ (n : ℕ) (f : Fin n → Weight t k),
      Nonempty (X ≅ ⨁ fun i => (f i).integrableModule) :=
  HasFiniteLength.decomposition_of_split _ (LocallyFinite.finite_length ℂ X) h Weight.extension_split

theorem LevelBound.decomposition (h : LevelBound X) :
    ∃ (n : ℕ) (f : Fin n → Weight t k),
      Nonempty (X ≅ ⨁ fun i => (f i).integrableModule) := by
  apply decomposition_of_alcove_factors
  rintro S hs ⟨U,i,p,hi,hp⟩
  exact ((h.of_mono i).of_epi p).simple

theorem LevelBound.semisimple (h : LevelBound X) : IsFiniteSemisimple X := by
  obtain ⟨n,f,e⟩ := h.decomposition
  exact ⟨n,fun i => (f i).integrableModule,fun i => inferInstance,e⟩

end DynkinType

/-- Tensor products up to and including total level k split into actual alcove simples. -/
theorem Weight.tensor_decomposition (a b : Weight t k) (h : t.level a.val + t.level b.val ≤ k) :
    ∃ (n : ℕ) (f : Fin n → Weight t k),
      Nonempty (a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun i => (f i).integrableModule) :=
  (DynkinType.LevelBound.tensor a b h).decomposition

end CatLib.WZW
