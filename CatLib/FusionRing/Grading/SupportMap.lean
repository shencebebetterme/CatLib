/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:56:17 +08:00
-/
module

public import CatLib.FusionRing.Grading.Coarsening

/-! # Maps of the support of a positive basis

A map of labels preserving the support of each ordered product pulls
gradings back. The induced homomorphism on universal grading groups is
surjective whenever the original map of labels is surjective.
-/

@[expose] public section
namespace CatLib.PositiveBasis
variable {ι κ τ A D T G : Type*} [Ring A] [Ring D] [Ring T] [Group G]
    {B : PositiveBasis ι A} {E : PositiveBasis κ D} {P : PositiveBasis τ T}
    (f : ι → κ)
    (hf : ∀ i j r, B.coeff i j r ≠ 0 → E.coeff (f i) (f j) (f r) ≠ 0)

/-- Pull degrees back along a map preserving products on supports. -/
def Grading.comapLabels (d : E.Grading G) : B.Grading G where
  degree i := d.degree (f i)
  mul_degree i j r h := d.mul_degree _ _ _ (hf i j r h)

theorem Grading.comapLabels_coarsen {H : Type*} [Group H] (d : E.Grading G) (p : G →* H) :
    (d.coarsen p).comapLabels f hf = (d.comapLabels f hf).coarsen p := rfl

/-- Functoriality of the universal grading group on label maps. -/
def universalGradingMap : B.UniversalGradingGroup →* E.UniversalGradingGroup :=
  (E.universalGrading.comapLabels f hf).lift B

theorem universalGradingMap_degree (i : ι) :
    universalGradingMap f hf (B.universalGrading.degree i) = E.universalGrading.degree (f i) :=
  (E.universalGrading.comapLabels f hf).lift_degree B i

theorem universalGradingMap_surjective (surj : Function.Surjective f) :
    Function.Surjective (universalGradingMap f hf) := by
  intro x
  apply PresentedGroup.generated_by E.degreeRelations (universalGradingMap f hf).range _ x
  intro j
  obtain ⟨i,rfl⟩ := surj j
  exact ⟨_, universalGradingMap_degree f hf i⟩

theorem universalGradingMap_id :
    universalGradingMap (B := B) (E := B) id (fun _ _ _ h => h) =
      MonoidHom.id B.UniversalGradingGroup := by
  apply PresentedGroup.ext
  intro i
  exact universalGradingMap_degree (B := B) (E := B) id (fun _ _ _ h => h) i

theorem universalGradingMap_comp (g : κ → τ)
    (hg : ∀ i j r, E.coeff i j r ≠ 0 → P.coeff (g i) (g j) (g r) ≠ 0) :
    (universalGradingMap g hg).comp (universalGradingMap f hf) =
      universalGradingMap (B := B) (E := P) (g ∘ f) (fun i j r h => hg _ _ _ (hf i j r h)) := by
  apply PresentedGroup.ext
  intro i
  exact ((congrArg (universalGradingMap g hg) (universalGradingMap_degree f hf i)).trans
    (universalGradingMap_degree g hg (f i))).trans
      (universalGradingMap_degree (B := B) (E := P) (g ∘ f)
        (fun i j r h => hg _ _ _ (hf i j r h)) i).symm

theorem lift_comapLabels (d : E.Grading G) :
    (d.lift E).comp (universalGradingMap f hf) = (d.comapLabels f hf).lift B := by
  apply Grading.lift_unique
  intro i
  exact (congrArg (d.lift E) (universalGradingMap_degree f hf i)).trans (d.lift_degree E (f i))

end CatLib.PositiveBasis
