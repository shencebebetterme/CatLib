/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:26:39 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.CochainComparison
public import CatLib.CategoryTheory.Homological.ModuleTransport

/-!
# Conventional Davydov–Yetter cohomology and relative Ext

The complex on multilinear natural families is isomorphic to the relative
injective model. The differential is computed by the alternating face formula
`differential`. The comparison works before imposing characteristic zero.
A universe lift allows a category of large objects with small morphism spaces.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and
relative homological algebra*, §4.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Multilinear
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} {D : Type*} [Category* C] [Category.{v} D]
    [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
    [F.Additive] [F.Linear k] [∀ X Y : D, Module.Finite k (X ⟶ Y)]
    (A B : RelativeCenter F) [HasRightDual B]

/-- The degree `n` module of conventional cochains with coefficients `A,B`. -/
abbrev term (n : ℕ) : ModuleCat.{max u v} k :=
  ModuleCat.of k (cochains F n A.1 (𝟙_ D) B.1 k)

local notation "δ" => Cobar.differential k A B (point k F)
local notation "E" => comparison k F A B

omit [F.Additive] [F.Linear k] [∀ X Y : D, Module.Finite k (X ⟶ Y)] [HasRightDual B] in
theorem cobar_sq (n : ℕ) : δ n ≫ δ (n+1) = 0 := by
  ext f
  change (f ≫ Cobar.d B (point k F) (n+1)) ≫ Cobar.d B (point k F) (n+2) = 0
  rw [Category.assoc, Cobar.d_comp_d, comp_zero]

/-- The cochain differential on multilinear natural transformations. -/
abbrev d (n : ℕ) : term k F A B n ⟶ term k F A B (n+1) :=
  ModuleTransport.differential.{u,v} (V := term k F A B) (δ) (E) n

/-- The transported map agrees on every input with the usual formula
`β_A − merge₁ + merge₂ − ⋯ + (−1)ⁿ⁺¹ β_B`. -/
theorem d_apply (n : ℕ) (t : term k F A B n) :
    (d k F A B n t).val = differential A B t.val := by
  let f := (comparison k F A B n).symm t
  change (comparison k F A B (n+1) (f ≫ Cobar.d B (point k F) (n+1))).val = _
  rw [comparison_d]
  dsimp [f]
  rw [LinearEquiv.apply_symm_apply]

/-- The conventional cochain complex of `F` with coefficients in the relative center. -/
abbrev complex : CochainComplex (ModuleCat.{max u v} k) ℕ :=
  ModuleTransport.complex.{u,v} (V := term k F A B) (δ) (cobar_sq k F A B) (E)

/-- **Comparison theorem**. The central injective resolution computes the
complex of ordinary multilinear natural transformations in all degrees. -/
def comparisonIso :
    ((ModuleCat.uliftFunctor.{u,v} k).mapHomologicalComplex _).obj
      (DavydovYetter.complex k F A B) ≅ complex k F A B :=
  ModuleTransport.iso.{u,v} (V := term k F A B) (δ) (cobar_sq k F A B) (E)

/-- The induced comparison `Extⁿ_{Z(F),D}(A,B) ≃ₗ[k] Hⁿ_DY(F,A,B)`. -/
def cohomologyEquiv (n : ℕ) :
    withCoefficients k F A B n ≃ₗ[k] (complex k F A B).homology n :=
  ModuleTransport.homologyEquiv.{u,v} (V := term k F A B) (δ) (cobar_sq k F A B) (E) n

/-- Conventional Davydov–Yetter cohomology of a linear tensor functor vanishes
in positive degree in characteristic zero. -/
theorem ocneanu [CharZero k] {n : ℕ} (hn : 0 < n) :
    IsZero ((complex k F A B).homology n) := by
  have := ModuleCat.subsingleton_of_isZero (ocneanu_withCoefficients k F A B hn)
  let := (cohomologyEquiv k F A B n).symm.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end CatLib.DavydovYetter.Multilinear
