/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:06:33 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.LocalCharacter
public import CatLib.TensorCategory.Tannaka.StageTranslation
public import CatLib.TensorCategory.Tannaka.SignedDescent

/-! # Descent of mixed characters

Fix a local character `a` from F to G on a small stage. Choose a
character `b` in the reverse direction on the larger stage. Translating
the smaller algebra on the vector side by `a ≫ b` and the larger algebra
on the covector side by `b ≫ d` gives the same evaluations at `d` and
`a`, respectively. This is just associativity of composition on words.
The common-point lemma then provides a character extending `a`.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed
open CategoryTheory Limits MonoidalCategory Module
open scoped TensorProduct


open Tannaka

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [RightRigidCategory C] [EssentiallySmall.{u} C] [Abelian C]
  (F G : C ⥤ ModuleCat.{u} k) [F.Monoidal] [G.Monoidal]
  [HasColimit (mixedDual F G)] [PreservesFiniteLimits F]
variable [Linear k C] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  [∀ X, FiniteDimensional k (G.obj X)]

theorem inclusion_point {s t : Finset C} (i : s ⊆ t) {X : C} (h : Word s X)
    (x : F.obj X) (φ : Dual k (G.obj X)) :
    Subalgebra.inclusion (stage_mono F G i) (point F G h x φ) =
      point F G (h.mono i) x φ := rfl

variable [BraidedCategory C]
  [∀ X, FiniteDimensional k (F.obj X)]

theorem translation_restrict {s t : Finset C} (i : s ⊆ t)
    {r : G ⟶ G} (hr : OnWords t r) (z : stage F G s) :
    stageTranslation (OnWords.id t F) hr (Subalgebra.inclusion (stage_mono F G i) z) =
      Subalgebra.inclusion (stage_mono F G i)
        (stageTranslation (OnWords.id s F) (hr.restrict i) z) := by
  induction z using stage_induction F G with
  | single X h x φ =>
    rw [inclusion_point F G i, stageTranslation_point, stageTranslation_point,
      inclusion_point F G i]
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]

theorem translation_square {s t : Finset C} (i : s ⊆ t) {a d : F ⟶ G} {b : G ⟶ F}
    (ha : OnWords s a) (hb : OnWords t b) (hd : OnWords t d)
    (χ : stage F G s →ₐ[k] k) (y : stage F G t →ₐ[k] k)
    (ea : ∀ X (h : Word s X) x φ, φ ((a.app X).hom x) = χ (point F G h x φ))
    (ed : ∀ X (h : Word t X) x φ, φ ((d.app X).hom x) = y (point F G h x φ))
    (z : stage F G s) :
    y (Subalgebra.inclusion (stage_mono F G i)
      (stageTranslation (ha.comp (hb.restrict i)) (OnWords.id s G) z)) =
      χ (stageTranslation (OnWords.id s F) ((hb.comp hd).restrict i) z) := by
  induction z using stage_induction F G with
  | single X h x φ =>
    rw [stageTranslation_point, stageTranslation_point, inclusion_point F G i,
      ← ed X (h.mono i), ← ea X h]
    rfl
  | add z w hz hw => rw [map_add,map_add,map_add,map_add,map_add,hz,hw]

variable [NeZero (2 : k)] [IsAlgClosed k]
  [PreservesFiniteLimits G] [HasColimit (mixedDual G F)]
  [Nontrivial (Mixed F G)] [Nontrivial (Mixed G F)]
  (c : SignedCoefficients (Mixed F G)) (c' : SignedCoefficients (Mixed G F))
include c c'

/-- Every finite-stage character lifts to a larger finite stage. -/
theorem extend_character {s t : Finset C} (i : s ⊆ t) (χ : stage F G s →ₐ[k] k) :
    ∃ z : stage F G t →ₐ[k] k, z.comp (Subalgebra.inclusion (stage_mono F G i)) = χ := by
  have := stage_finite F G s
  have := stage_finite F G t
  have := stage_finite G F t
  obtain ⟨ψ⟩ := c'.character_on_stage (stage G F t)
  obtain ⟨a,ha,ea⟩ := realize F G χ
  obtain ⟨b,hb,_⟩ := realize G F ψ
  refine c.lift (stage_mono F G i) χ
    (stageTranslation (ha.comp (hb.restrict i)) (OnWords.id s G)) ?_
  intro y
  obtain ⟨d,hd,ed⟩ := realize F G y
  refine ⟨stageTranslation (OnWords.id t F) (hb.comp hd),
    stageTranslation (OnWords.id s F) ((hb.comp hd).restrict i),
    translation_restrict F G i (hb.comp hd), translation_square F G i ha hb hd χ y ea ed⟩

/-- A character on the entire mixed algebra. No finite family is
assumed to generate the source category. -/
theorem exists_character : Nonempty (Mixed F G →ₐ[k] k) := by
  let : Nonempty C := ⟨𝟙_ C⟩
  exact c.character_of_stages (stage F G) (stage_mono F G) (stage_generate F G)
    (stage_cover F G) (stage_finite F G) (extend_character F G c c')

end CatLib.MatrixCoefficient.Mixed
