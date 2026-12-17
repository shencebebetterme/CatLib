/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:05:16 +08:00
-/
module

public import CatLib.HopfAlgebra.AssociatedGraded.GroupLike
public import CatLib.HopfAlgebra.Radford.PointedBosonization

/-! # EGNO 8.25.5 for an arbitrary pointed Hopf algebra

Take the associated graded Hopf algebra of the coradical filtration.
Projection to degree zero splits the embedding of the group algebra, so
Radford's theorem identifies the entire graded Hopf algebra with a
bosonization. The group in the bosonization is canonically the original
group of grouplikes.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPointedCoalgebra
open Coalgebra MonoidAlgebra RadfordBiproduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (pt : IsPointedCoalgebra k A)

/-- The chosen splitting carries all three compatibility instances when
the original Hopf algebra is pointed. -/
def coradicalGrading (_pt : IsPointedCoalgebra k A) : SplitGrading k A :=
  Coradical.splitting k A

instance : pt.coradicalGrading.IsFilteredAlgebra := Coradical.filteredAlgebra pt
instance : pt.coradicalGrading.IsFilteredCoalgebra := Coradical.filteredCoalgebra k A
instance : pt.coradicalGrading.IsFilteredAntipode := Coradical.filteredAntipode pt

/-- The Hopf algebra gr(A) of the coradical filtration, in the split model. -/
abbrev associatedGraded := pt.coradicalGrading.Graded

/-- The filtration underlying the chosen grading is exactly the coradical filtration. -/
theorem coradicalGrading_stage :
    pt.coradicalGrading.stage = coalgebraCoradicalFiltration k A := Coradical.stage_eq k A

/-- The positive-degree homogeneous spaces are the usual successive quotients. -/
def associatedGradedLayer (n : ℕ) :
    (coalgebraCoradicalFiltration k A (n+1) ⧸ (coalgebraCoradicalFiltration k A n).comap
      (coalgebraCoradicalFiltration k A (n+1)).subtype) ≃ₗ[k] pt.coradicalGrading.summand (n+1) := by
  rw [← pt.coradicalGrading_stage]
  exact pt.coradicalGrading.quotientEquiv n

/-- The graded coalgebra is again pointed, over the same ground field. -/
theorem associatedGraded_pointed : IsPointedCoalgebra k pt.associatedGraded :=
  pt.coradicalGrading.graded_pointed pt

theorem associatedGraded_coradical :
    pt.coradicalGrading.summand 0 = coalgebraCoradicalFiltration k pt.associatedGraded 0 :=
  pt.coradicalGrading.graded_coradical_zero pt (Coradical.part_zero _ _)

/-- EGNO 8.25.5, identification of the two groups of grouplikes. -/
def associatedGradedGroup : GroupLike k A ≃* GroupLike k pt.associatedGraded :=
  pt.coradicalGrading.groupLikeMulEquiv

@[simp] theorem associatedGradedGroup_val (g : GroupLike k A) :
    (pt.associatedGradedGroup g).val = (show pt.associatedGraded from g.val) := rfl

theorem associatedGraded_counit (n : ℕ) (hn : n ≠ 0) (x : pt.associatedGraded)
    (hx : x ∈ pt.coradicalGrading.summand n) : counit (R := k) x = 0 :=
  pt.coradicalGrading.augmentation_of_pos hn hx

theorem associatedGraded_comul (n : ℕ) (x : pt.associatedGraded)
    (hx : x ∈ pt.coradicalGrading.summand n) :
    comul (R := k) x ∈ tensorDegree pt.coradicalGrading.summand n :=
  pt.coradicalGrading.gr_homogeneous (pt.coradicalGrading.tensor pt.coradicalGrading)
    (comul (R := k) (A := A)) n x hx

local notation "𝕂" => MonoidAlgebra k (GroupLike k (associatedGraded pt))
local notation "ι" => liftGroupLikeBialgHom (R := k) (A := associatedGraded pt)

/-- The Hopf projection of the associated graded onto its grouplike algebra. -/
abbrev associatedGradedProjection : pt.associatedGraded →ₐc[k] 𝕂 :=
  pointedProjection _ pt.associatedGraded_counit pt.associatedGraded_comul
    pt.associatedGraded_pointed pt.associatedGraded_coradical

theorem associatedGradedProjection_split (g : 𝕂) : pt.associatedGradedProjection ((ι) g) = g :=
  pointedProjection_inclusion _ pt.associatedGraded_counit pt.associatedGraded_comul
    pt.associatedGraded_pointed pt.associatedGraded_coradical g

/-- EGNO 8.25.5. Multiplication gives the Hopf algebra equivalence B#kG ≃ gr(A). -/
def associatedGradedBosonization :
    Bosonization (k := k) (A := pt.associatedGraded) (K := 𝕂) (ι)
      pt.associatedGradedProjection pt.associatedGradedProjection_split ≃ₐc[k] pt.associatedGraded :=
  pointedBosonizationEquiv _ pt.associatedGraded_counit pt.associatedGraded_comul
    pt.associatedGraded_pointed pt.associatedGraded_coradical

/-- The image of the Radford projector is a Hopf algebra in Yetter–Drinfeld modules. -/
def associatedGradedBraidedHopf :=
  pointedBraidedHopfAlgebra _ pt.associatedGraded_counit pt.associatedGraded_comul
    pt.associatedGraded_pointed pt.associatedGraded_coradical

end CatLib.IsPointedCoalgebra
