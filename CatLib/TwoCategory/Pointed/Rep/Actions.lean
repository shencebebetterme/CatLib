/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:55:31 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Comparison
public import CatLib.TwoCategory.Pointed.Rep.Discrete
public import CatLib.TwoCategory.Pointed.Rep.Lines
public import CatLib.Models.GradedVec.Twist.Dimension

/-! # From linearized 2-representations to ordinary weak actions

The comparison for a possibly nontrivial anomaly `ω` takes values in
representations of the scalar 2-group. For `ω = 1` we can also forget the
scalar arrows. In either case the functors on hom categories are
equivalences, even over non-algebraically closed fields. The assertions
concern intertwiners between the given actions and detection of
equivalences of objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Pointed
open CategoryTheory MonoidalCategory GradedVec TwistedGradedVec
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω)
local notation "T" => TwistedGradedVec ω hω
local notation "D" => SkeletalCocycle ω hω

/-- Twisting the associator does not affect the scalar endomorphisms
of a homogeneous line. -/
theorem split : IsSplit k T := by
  intro X hX
  obtain ⟨a, ⟨q⟩⟩ := @line_iso_simple k _ G X hX
  exact bijective_algebraMap_end_of_iso q (line_scalars k a)

/-- Identify the homogeneous line of a given simple class with its
chosen representative. -/
def representative (i : SimpleClass T) : basis hω ((degreeClasses hω).symm i) ≅ i.rep :=
  (SimpleClass.of_eq_iff.mp (((degreeClasses hω).apply_symm_apply i).trans i.of_rep.symm)).some

/-- The weak action of the skeletal scalar 2-group in the presence of
the anomaly `ω`. -/
def scalarAction : Pseudofunctor (Rep hω) (TwoGroupAction k hω.trivialAction) :=
  WeakAction.comparison (lines hω)

private theorem act_smul {C : Type*} [Category.{u} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] {M : ModCat.{u,u+1} k C} (m : M) (X : C) (a : k) :
    (MonoidalLeftAction.actionRight C m).map (a • 𝟙 X) = a • 𝟙 _ := by
  let : (MonoidalLeftAction.actionRight C m).Additive :=
    Functor.additive_of_preserves_binary_products _
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

/-- On every object of the module, the coefficient 2-cell `r : g ⟶ g`
acts by the scalar `r`. This is a restriction on the image of `scalarAction`. -/
theorem lineCoefficient (M : Rep hω) (m : M) (g : G) (r : kˣ) :
    (MonoidalLeftAction.actionRight D (show (scalarAction hω).obj M from m)).map
        (⟨rfl, r⟩ : (⟨g⟩ : D) ⟶ ⟨g⟩) =
      (r : k) • 𝟙 _ := by
  change (MonoidalLeftAction.actionRight T m).map ((lines hω).map _) =
    (r : k) • 𝟙 _
  rw [lines_scalar]
  exact act_smul (M := M) m (basis hω g) (r : k)

section
variable [Finite G]

/-- The lines exhaust the simple objects of the acting category. -/
def linesLabels : WeakAction.Labels (k := k) (lines hω) where
  index := (show D ≃ G from
    ⟨fun x => x.degree, fun g => ⟨g⟩, fun _ => rfl, fun _ => rfl⟩).trans (degreeClasses hω)
  comparison := representative hω

/-- Every intertwiner of the associated scalar 2-group actions extends
to a module functor, with full faithfulness on modifications. -/
theorem scalar_onHom (M N : Rep hω) :
    ((scalarAction hω).mapFunctor M N).IsEquivalence :=
  (linesLabels hω).isEquivalence (split hω) M N

theorem scalar_equivalent_iff (M N : Rep hω) :
    Nonempty (Bicategory.Equivalence M N) ↔
      Nonempty (Bicategory.Equivalence ((scalarAction hω).obj M) ((scalarAction hω).obj N)) :=
  equivalent_iff_of_local_equivalence _ (scalar_onHom hω) M N

end

section
variable (k G)

/-- In the absence of an anomaly, just act by the homogeneous lines. -/
abbrev groupLines := discreteEmbedding k G ⋙ lines (trivialAnomaly k G)

/-- The ordinary weak action on a finite semisimple category. -/
def groupAction : Pseudofunctor (Rep (trivialAnomaly k G)) (GroupAction k G) :=
  WeakAction.comparison (groupLines k G)

variable [Finite G]

def groupLabels : WeakAction.Labels (k := k) (groupLines k G) where
  index := (show Discrete G ≃ G from
    ⟨Discrete.as, Discrete.mk, fun _ => rfl, fun _ => rfl⟩).trans (degreeClasses (trivialAnomaly k G))
  comparison := representative (trivialAnomaly k G)

/-- In the untwisted case the ordinary group action already detects all
intertwiners and modifications. -/
theorem group_onHom (M N : Rep (trivialAnomaly k G)) :
    ((groupAction k G).mapFunctor M N).IsEquivalence :=
  (groupLabels k G).isEquivalence (split (trivialAnomaly k G)) M N

theorem group_equivalent_iff (M N : Rep (trivialAnomaly k G)) :
    Nonempty (Bicategory.Equivalence M N) ↔
      Nonempty (Bicategory.Equivalence ((groupAction k G).obj M) ((groupAction k G).obj N)) :=
  equivalent_iff_of_local_equivalence _ (group_onHom k G) M N

end
end CatLib.TwoCategory.Pointed
