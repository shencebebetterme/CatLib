/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:07:20 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Realization

/-! # Comparing markings by an isometry commuting with the embeddings -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]

abbrev Emb (C D : PointedBraidedFusion k) :=
  LinearBraidedEmbedding k C.carrier D.carrier

abbrev mark (i : Emb C D) : U C →* U D := units (hom (C := C) (D := D) i)

omit [IsAlgClosed k] in
theorem mark_injective (i : Emb C D) : Function.Injective (mark i) :=
  units_embedding (C := C) (D := D) i

theorem mark_scalar (i : Emb C D) (x : U C) : scalar D (mark i x) = scalar C x :=
  q_map (hom (C := C) (D := D) i) x

theorem over_iff (i : Emb C D) (j : Emb C E) :
    LinearBraidedEmbedding.Over i j ↔
      ∃ p : U D ≃* U E, (∀ x, scalar E (p x) = scalar D x) ∧ ∀ x, p (mark i x) = mark j x := by
  constructor
  · rintro ⟨e,v,t⟩
    let a : D ≅ E := isoOfEquivalence e
    refine ⟨unitEquiv a,q_map a.hom,fun x => ?_⟩
    have b : hom (C := C) (D := D) i ≫ a.hom = hom (C := C) (D := E) j :=
      Quotient.sound (show MonoidallyIsomorphic (i.F ⋙ e.equiv.functor) j.F from ⟨v,t⟩)
    exact (units_comp _ _ x).symm.trans (congrArg (fun u => units u x) b)
  · rintro ⟨p,h,d⟩
    obtain ⟨e,r⟩ := exists_equivalence p h
    let a : D ≅ E := isoOfEquivalence e
    have b : hom (C := C) (D := D) i ≫ a.hom = hom (C := C) (D := E) j := by
      apply units_injective
      apply MonoidHom.ext
      intro x
      rw [units_comp,show units a.hom = p.toMonoidHom from r]
      exact d x
    exact ⟨e,Quotient.exact b⟩

end CatLib.PointedBraidedFusion
