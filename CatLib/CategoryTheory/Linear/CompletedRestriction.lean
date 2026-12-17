/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:42:29 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.CompletedBraided
public import CatLib.CategoryTheory.Linear.RetractExtension

/-! # Restriction to the generators of an additive idempotent completion

The composite embedding detects arrows out of values of additive
functors. Restriction of additive functors along it is fully faithful
and recovers any functor extended by the two universal constructions.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory Limits Idempotents Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts D]

/-- The composite of the singleton and idempotent embeddings. -/
abbrev inclusion (C : Type u) [Category.{v} C] [Preadditive C] :
    C ⥤ Karoubi (Mat_ C) := Mat_.embedding C ⋙ toKaroubi _

section
variable [IsIdempotentComplete D] (F : C ⥤ D) [F.Additive]

/-- Extending to retracts preserves the original functor up to isomorphism. -/
def restrictionToSums : toKaroubi (Mat_ C) ⋙ complete F ≅ Mat_.lift F :=
  let J := Mat_.lift F
  let e := toKaroubiEquivalence D
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight ((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app J) e.inverse ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft J e.unitIso.symm ≪≫ Functor.rightUnitor J

/-- Restricting the completed functor to singleton generators. -/
def completeIso : inclusion C ⋙ complete F ≅ F :=
  Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (restrictionToSums F) ≪≫ Mat_.embeddingLiftIso F

instance completeLinear (k : Type*) [CommRing k] [Linear k C] [Linear k D] [F.Linear k] :
    (complete F).Linear k := by
  let := Functor.linear_of_iso k (restrictionToSums F).symm
  exact RetractExtension.linear_of_restrict (toKaroubi (Mat_ C)) (fullyFaithfulToKaroubi _)
    (fun X => ⟨X.X, ⟨X.retract⟩⟩) k _

end

variable {F G : Karoubi (Mat_ C) ⥤ D} [F.Additive] [G.Additive]

omit [HasFiniteBiproducts D] in
/-- The images of all maps from singleton generators are jointly epic. -/
theorem complete_hom_ext (F : Karoubi (Mat_ C) ⥤ D) [F.Additive]
    {X : Karoubi (Mat_ C)} {Y : D} {a b : F.obj X ⟶ Y}
    (h : ∀ (x : C) (i : (inclusion C).obj x ⟶ X), F.map i ≫ a = F.map i ≫ b) : a = b := by
  apply (cancel_epi (F.map X.retract.r)).mp
  let H := toKaroubi (Mat_ C) ⋙ F
  apply (cancel_epi (Mat_.additiveObjIsoBiproduct H X.X).inv).mp
  apply biproduct.hom_ext'
  intro i
  rw [Mat_.ι_additiveObjIsoBiproduct_inv_assoc, Mat_.ι_additiveObjIsoBiproduct_inv_assoc]
  simp only [H, Functor.comp_map, ← F.map_comp_assoc]
  exact h _ _

omit [G.Additive] [HasFiniteBiproducts D] in
theorem complete_nat_ext {a b : F ⟶ G}
    (h : ∀ x, a.app ((inclusion C).obj x) = b.app ((inclusion C).obj x)) : a = b := by
  ext X
  apply complete_hom_ext F
  intro x i
  rw [a.naturality,b.naturality,h]

/-- Extend natural transformations between the restrictions uniquely. -/
theorem extend_transformation (a : inclusion C ⋙ F ⟶ inclusion C ⋙ G) :
    ∃ b : F ⟶ G, ∀ x, b.app ((inclusion C).obj x) = a.app x := by
  obtain ⟨m,hm,_⟩ := existsUnique_natTrans
    (F := toKaroubi (Mat_ C) ⋙ F) (G := toKaroubi (Mat_ C) ⋙ G) a
  let E := whiskeringLeftObjToKaroubiFullyFaithful (C := Mat_ C) (D := D)
  refine ⟨E.preimage m, fun x => ?_⟩
  exact (NatTrans.congr_app (E.map_preimage m) ((Mat_.embedding C).obj x)).trans
    (NatTrans.congr_app hm x)

/-- Extend an isomorphism on the generators. -/
theorem extend_iso (a : inclusion C ⋙ F ≅ inclusion C ⋙ G) :
    ∃ b : F ≅ G, ∀ x, b.hom.app ((inclusion C).obj x) = a.hom.app x := by
  obtain ⟨f,hf⟩ := extend_transformation (F := F) (G := G) a.hom
  obtain ⟨g,hg⟩ := extend_transformation (F := G) (G := F) a.inv
  refine ⟨⟨f,g,?_,?_⟩,hf⟩
  · apply complete_nat_ext
    intro x
    rw [NatTrans.comp_app,hf,hg,a.hom_inv_id_app]
    rfl
  · apply complete_nat_ext
    intro x
    rw [NatTrans.comp_app,hg,hf,a.inv_hom_id_app]
    rfl

end CatLib.AdditiveEnvelope
