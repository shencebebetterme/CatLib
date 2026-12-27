/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:24:32 +08:00
-/
module

public import CatLib.FusionCategory.Morita.ComparisonProduct
public import CatLib.FusionCategory.Morita.TranslationIsomorphism

/-!
# Transport of central translations along bimodule equivalences

Pulling back the target comparison identifies the square on module
objects with the intertwining condition on the source. Uniqueness then
implies functoriality, including compatibility with isomorphisms of
bimodule functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralTranslationComparison
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open FiniteSemisimpleBimoduleCategory

universe u z
variable {k : Type u} [Field k] {C D : Type z} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M N P : FiniteSemisimpleBimoduleCategory.{z,u} k C D}
    {F G H : Center C ⥤ Center D} [F.Monoidal] [G.Monoidal] [H.Monoidal]

variable [M.rightActionDual.IsEquivalence] [N.rightActionDual.IsEquivalence]
    [P.rightActionDual.IsEquivalence]
    (e : CentralTranslationComparison M.carrier (F ⋙ CenterOpposite.functor D))
    (d : CentralTranslationComparison N.carrier (G ⋙ CenterOpposite.functor D))
    (t : CentralTranslationComparison P.carrier (H ⋙ CenterOpposite.functor D))
    (J : BimoduleCategoryEquivalence C D M.carrier N.carrier)

omit [M.rightActionDual.IsEquivalence] in
/-- The square for a reindexed target holds precisely when the map of
labels intertwines the source crossing with the pulled-back crossing. -/
theorem preservedBy_reindex_iff_intertwines_pull (α : F ≅ G) [α.hom.IsMonoidal] :
    e.PreservedBy (reindexTranslation d α) J.functor ↔
      e.Intertwines (d.pull J.functor J.toEquivalence.fullyFaithfulFunctor) α.hom := by
  let ff := J.toEquivalence.fullyFaithfulFunctor
  unfold PreservedBy Intertwines
  refine forall_congr' fun Z => forall_congr' fun m => ?_
  let g := (α.hom.app Z).f
  let : IsIso g := inferInstanceAs (IsIso ((Center.forget D).map (α.hom.app Z)))
  let T := J.functor.toFunctor
  have h : T.obj m ⊴ᵣ g ≫ μₗ T (mop (G.obj Z).1) m =
      μₗ T (mop (F.obj Z).1) m ≫ T.map (m ⊴ᵣ g) := μₗ_naturality_left T g.mop m
  rw [← cancel_mono (T.map (m ⊴ᵣ g))]
  erw [Category.assoc, ← Functor.map_comp, Category.assoc, ← h,
    ← Category.assoc, reindexTranslation_app, ← d.pull_preservedBy J.functor ff,
    cancel_epi]
  exact ⟨ff.map_injective, congrArg T.map⟩

/-- Every bimodule equivalence induces a monoidal comparison on centers. -/
theorem exists_changeIso_of_equivalence :
    ∃ α : F ≅ G, ∃ _ : α.hom.IsMonoidal,
      e.PreservedBy (reindexTranslation d α) J.functor := by
  obtain ⟨α,hα,h⟩ := exists_iso M e (d.pull J.functor J.toEquivalence.fullyFaithfulFunctor)
  exact ⟨α,hα,(e.preservedBy_reindex_iff_intertwines_pull d J α).mpr h⟩

/-- The canonical monoidal isomorphism on centers induced by a bimodule equivalence. -/
def changeIso : F ≅ G := (e.exists_changeIso_of_equivalence d J).choose

instance changeIso_monoidal : (e.changeIso d J).hom.IsMonoidal :=
  (e.exists_changeIso_of_equivalence d J).choose_spec.choose

theorem changeIso_preservedBy :
    e.PreservedBy (reindexTranslation d (e.changeIso d J)) J.functor :=
  (e.exists_changeIso_of_equivalence d J).choose_spec.choose_spec

/-- The square on module objects characterizes the change isomorphism uniquely. -/
theorem changeIso_unique (α : F ≅ G) [α.hom.IsMonoidal]
    (h : e.PreservedBy (reindexTranslation d α) J.functor) : e.changeIso d J = α := by
  apply Iso.ext
  exact ((e.preservedBy_reindex_iff_intertwines_pull d J _).mp
    (e.changeIso_preservedBy d J)).unique_of_rightActionDual
      ((e.preservedBy_reindex_iff_intertwines_pull d J _).mp h)

/-- A bimodule equivalence determines exactly one monoidal isomorphism
between the two central transports compatible with the given crossings. -/
theorem existsUnique_changeIso :
    ∃! α : F ≅ G, ∃ _ : α.hom.IsMonoidal,
      e.PreservedBy (reindexTranslation d α) J.functor := by
  refine ⟨e.changeIso d J, ⟨inferInstance, e.changeIso_preservedBy d J⟩, ?_⟩
  rintro α ⟨hα,h⟩
  exact (e.changeIso_unique d J α h).symm

@[simp] theorem changeIso_refl :
    e.changeIso e (BimoduleCategoryEquivalence.refl C D M.carrier) = Iso.refl F := by
  let : (Iso.refl F).hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))
  apply e.changeIso_unique
  intro Z m
  change 𝟙 _ ≫ (e.iso Z m).hom = ((e.iso Z m).hom ≫ m ⊴ᵣ 𝟙 _) ≫ 𝟙 _
  erw [Category.id_comp, actionHomRight_id, Category.comp_id, Category.comp_id]

theorem changeIso_of_iso (K : BimoduleCategoryEquivalence C D M.carrier N.carrier)
    (i : J.functor ≅ K.functor) : e.changeIso d J = e.changeIso d K :=
  e.changeIso_unique d J _ ((e.changeIso_preservedBy d K).of_iso i.symm)

/-- Composing changes of bimodule composes the induced isomorphisms on centers. -/
theorem changeIso_trans (K : BimoduleCategoryEquivalence C D N.carrier P.carrier) :
    e.changeIso t (J.trans K) = e.changeIso d J ≪≫ d.changeIso t K := by
  let α := e.changeIso d J
  let β := d.changeIso t K
  let : (α ≪≫ β).hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (α.hom ≫ β.hom))
  have hi : (reindexTranslation d α).Intertwines d α.hom := reindexTranslation_app d α
  have hj := (d.preservedBy_reindex_iff_intertwines_pull t K β).mp (d.changeIso_preservedBy t K)
  apply e.changeIso_unique t (J.trans K) (α ≪≫ β)
  exact (e.changeIso_preservedBy d J).comp
    (((reindexTranslation d α).preservedBy_reindex_iff_intertwines_pull t K (α ≪≫ β)).mpr
      (hi.comp hj))

@[simp] theorem changeIso_symm : d.changeIso e J.symm = (e.changeIso d J).symm := by
  have h := e.changeIso_of_iso e (J.trans J.symm)
    (BimoduleCategoryEquivalence.refl C D M.carrier) J.unitIso.symm
  rw [e.changeIso_trans d e J J.symm, changeIso_refl] at h
  apply Iso.ext
  apply (cancel_epi (e.changeIso d J).hom).mp
  rw [Iso.symm_hom, Iso.hom_inv_id]
  exact congrArg Iso.hom h

/-- A bimodule autoequivalence induces a monoidal change of the central
transport `F` through its left and right lineators. -/
theorem exists_changeIso (J : BimoduleCategoryEquivalence C D M.carrier M.carrier) :
    ∃ α : F ≅ F, ∃ _ : α.hom.IsMonoidal,
      e.PreservedBy (reindexTranslation e α) J.functor :=
  e.exists_changeIso_of_equivalence e J

variable [IsAlgClosed k] [CharZero k]

/-- Every monoidal change `α : F ≅ F` on an invertible bimodule is realized
by a bimodule autoequivalence. -/
theorem exists_changeEquivalence (h : M.HasInverse) (α : F ≅ F) [α.hom.IsMonoidal] :
    ∃ J : BimoduleCategoryEquivalence C D M.carrier M.carrier,
      e.PreservedBy (reindexTranslation e α) J.functor :=
  h.exists_translation_equivalence e (reindexTranslation e α)

end CatLib.CentralTranslationComparison
