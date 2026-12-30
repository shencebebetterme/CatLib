/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:45:18 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.SingleGauge
public import CatLib.FusionCategory.NearGroup.WeylEquality
public import CatLib.FusionCategory.FusionMultiplicity.Equivalences
import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Recognizing tensor equivalence from one-dimensional Weyl blocks -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open TensorCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G D : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [Unique D] {N : Rules I M} {S : NearGroup N G}
  {R Q : N.Recoupling ℂ} {coord : G × D ≃ M}

theorem WeylForm.scalar_ext (h : S.WeylForm R coord) (g : S.WeylForm Q coord)
    (vac : S.cross R 0 0 ≠ 0) (eq : S.scalars R coord = S.scalars Q coord)
    (cap : S.capValue R coord = S.capValue Q coord) : R = Q := by
  apply h.ext g vac (congrArg Scalars.vacuum eq) (congrArg Scalars.pair eq)
  · funext a
    exact Matrix.uniqueEquiv.injective (congrFun (congrArg Scalars.phase eq) a)
  · exact Matrix.uniqueEquiv.injective (congrArg Scalars.turn eq)
  · exact Matrix.uniqueEquiv.injective cap
  · funext a i j l m
    rw [Subsingleton.elim i default,Subsingleton.elim j default,
      Subsingleton.elim l default,Subsingleton.elim m default]
    exact congrFun (congrArg Scalars.core eq) a

theorem WeylForm.change_scale (h : S.WeylForm R coord) (g : S.WeylForm Q coord)
    (vac : S.cross R 0 0 ≠ 0) (eq : S.scalars R coord = S.scalars Q coord) :
    ∃ u : N.VertexGauge ℂ, u • R = Q := by
  have tv : S.cross R 0 0 = S.cross Q 0 0 := congrArg Scalars.vacuum eq
  obtain ⟨U,u⟩ := scale_match (D := D) (h.scalar_units vac).2.1
    (g.scalar_units (tv ▸ vac)).2.1
  refine ⟨S.reducedGauge coord U,(h.rebase U).scalar_ext g ?_ ?_ ?_⟩
  · rwa [S.reduced_vacuum]
  · rwa [S.reduced_scalars]
  · rwa [S.reduced_capValue]

/-- An isomorphism of scalar systems gives an actual linear tensor equivalence. -/
theorem WeylForm.congr (h : S.WeylForm R coord) (g : S.WeylForm Q coord)
    (vac : S.cross R 0 0 ≠ 0) (f : G ≃+ G)
    (eq : S.scalars R coord = (S.scalars Q coord).comap f) :
    IsTensorEquivalent ℂ R.Space Q.Space := by
  rw [← S.permute_scalars] at eq
  obtain ⟨u,hu⟩ := h.change_scale (g.permute f) vac eq
  exact (R.change_basis u).trans ((Rules.Recoupling.equal_systems _ _ hu).trans
    ((S.relabel f (permuteSlots coord f)).equivalent Q).symm)

end CatLib.FusionMultiplicity.NearGroup
