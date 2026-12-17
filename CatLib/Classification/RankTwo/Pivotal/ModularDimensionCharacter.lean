/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Grothendieck.TableCharacter
public import CatLib.FusionCategory.Center.PositiveCharacter
public import CatLib.FusionCategory.Dimension.RankTwo

/-! # Positive Grothendieck characters from simple dimensions -/

@[expose] public section

noncomputable section

namespace CatLib.ModularDimension
open CatLib.RankTwo CatLib.FusionCenter

open CategoryTheory CatLib
open CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every rank-two complex fusion category has a positive real ring character
on its actual Grothendieck ring. -/
theorem rankTwo_positive_character (hr : Fintype.card (SimpleClass C) = 2) :
    ∃ χ : GrothendieckRing C →+* ℝ, ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep) := by
  let l := (Fintype.equivFinOfCardEq hr).symm
  let e := (Equiv.swap 0 (l.symm (fusionUnitClass ℂ))).trans l
  have he : e 0 = fusionUnitClass ℂ := by simp [e]
  let n := categoryTable ℂ e 1 1 1
  let d : Fin 2 → ℝ := ![1, simpleDimension n]
  have hd : (categoryTable ℂ e).DimensionCharacter d := by
    rw [category_table_normal_form ℂ e he]
    exact dimensionCharacter n
  obtain ⟨χ,hχ⟩ := exists_character e d hd
  refine ⟨χ,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [hχ]
  exact hd.positive j

section Pullback

open CategoryTheory.Limits

section

variable {E : Type*} [Category* E] [Abelian E] [MonoidalCategory E]
    (F : E ⥤ C) [F.Monoidal] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A faithful exact tensor functor into a category of rank two supplies a
positive character, including for a categorical sphericalization. -/
theorem positive_character_of_rankTwo_functor [F.Faithful] (hr : Fintype.card (SimpleClass C) = 2) :
    ∃ χ : GrothendieckRing E →+* ℝ, ∀ i : SimpleClass E, 0 < χ (GrothendieckRing.of i.rep) := by
  obtain ⟨χ,hpos⟩ := rankTwo_positive_character hr
  refine ⟨pullCharacter F χ,fun i => ?_⟩
  unfold pullCharacter
  rw [GrothendieckRing.lift_of]
  apply character_positive χ hpos
  intro hz
  exact id_nonzero i.rep (F.map_injective (by rw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_zero]; exact hz))

end

variable {E : Type*} [Category* E] [FusionCategory ℂ E]
    (F : E ⥤ C) [F.Monoidal] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A spherical category with a faithful exact tensor functor into a rank-two
category satisfies ENO dimension divisibility as soon as its actual center
realizes modular data compatible with its pivot. -/
theorem quotient_of_spherical_rankTwo_functor [F.Faithful] [Fintype (SimpleClass E)]
    (hr : Fintype.card (SimpleClass C) = 2) (p : PivotalStructure E) (hs : p.IsSpherical) :
    let := centerRigid (C := E)
    let := fusionCategory_center ℂ E
    ∀ {I : Type*} [Fintype I] [DecidableEq I] {D : ModularDatum ℂ I}
      (Q : D.Categorification (Center E)), CenterTwistInducedBy p Q.ribbon.toBraidingTwist →
      IsIntegral ℤ ((∑ i : SimpleClass E, pivotalDimension ℂ p i.rep ^ 2) /
        (fusionGlobalFPDim (C := E) ℂ : ℂ)) := by
  let := centerRigid (C := E)
  let := fusionCategory_center ℂ E
  let : Finite (SimpleClass (Center E)) := finite_center_simples (C := E) ℂ
  let := Fintype.ofFinite (SimpleClass (Center E))
  dsimp only
  intro I _ _ D Q ht
  obtain ⟨χ,hpos⟩ := positive_character_of_rankTwo_functor F hr
  exact base_quotient_isIntegral χ Q p ht (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := E)).symm (hs i.rep).symm) hpos

end Pullback

end CatLib.ModularDimension
