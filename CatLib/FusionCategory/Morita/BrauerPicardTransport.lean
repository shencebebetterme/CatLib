/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:00:41 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardProduct
public import CatLib.FusionCategory.Morita.RegularComparison
public import CatLib.FusionCategory.BraidedAutGroupoid

/-!
# The Brauer–Picard correspondence on arrows

For each bimodule equivalence transport the central crossings by its two
lineators. Every monoidal change of crossings is realized in this way,
uniquely up to bimodule isomorphism. We use the left-to-right order of
transport throughout this file.

See quantum-topology R1248 (4934c65), copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.BrauerPicard
open CategoryTheory MonoidalCategory BraidedEquivalenceGroupoid
open FiniteSemisimpleBimoduleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]

attribute [local instance] FusionCategory.center
local instance : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

/-- Center autoequivalences in the order of left-to-right transport. -/
abbrev Transports (k : Type u) [Field k] (C : Type (u+1)) [Category.{u} C]
    [FusionCategory k C] := BraidedEquivalenceGroupoid k (Center C) (Center C)

variable (M N P : BrauerPicard k C)
abbrev transport := M.property.centerEquivalence.equiv.functor

instance rightActionDual : M.val.rightActionDual.IsEquivalence :=
  M.property.rightActionDual_isEquivalence

/-- The given center transport agrees with the one computed from any exact
Morita presentation of the bimodule. -/
theorem transport_iso (A : MoritaModule k C C)
    (e : BimoduleCategoryEquivalence C C A.carrier M.val.carrier) :
    A.transport.Isomorphic M.property.centerEquivalence :=
  (A.dual.selected_iff _).mpr
    ⟨M.property.translation.pull e.functor e.toEquivalence.fullyFaithfulFunctor⟩

theorem equivalent_of_transport (h : MonoidallyIsomorphic (transport M) (transport N)) :
    Nonempty (BimoduleCategoryEquivalence C C M.val.carrier N.val.carrier) := by
  obtain ⟨e⟩ := recovered M
  obtain ⟨d⟩ := recovered N
  obtain ⟨J⟩ := (asMorita M).transport_injective (asMorita N)
    (MonoidallyIsomorphic.trans (G := transport M) (transport_iso M _ e)
      (h.trans (MonoidallyIsomorphic.symm (transport_iso N _ d))))
  exact ⟨(e.symm.trans J).trans d⟩

abbrev onCenter : Transports k C := (BraidedAut.ofLinear M.property.centerEquivalence).unmop

variable {M N P}

def mapCenter (e : BimoduleCategoryEquivalence C C M.val.carrier N.val.carrier) :
    onCenter M ⟶ onCenter N :=
  (BraidedEquivalenceGroupoid.isoMk (M.property.translation.changeIso N.property.translation e)
    (inferInstanceAs (M.property.translation.changeIso N.property.translation e).hom.IsMonoidal)).hom

variable (k C)

/-- The action on centers determined by the actual central crossings. -/
def transportFunctor : BrauerPicard k C ⥤ Transports k C where
  obj := onCenter
  map {M N} f := Quotient.liftOn
    (show Quotient (InvertibleBimoduleRepresentative.arrowSetoid M N) from f)
    mapCenter (by
      rintro e d ⟨i⟩
      apply hom_ext
      intro X
      exact NatTrans.congr_app (congrArg Iso.hom
        (M.property.translation.changeIso_of_iso N.property.translation e d i)) X)
  map_id M := hom_ext fun X => NatTrans.congr_app
    (congrArg Iso.hom M.property.translation.changeIso_refl) X
  map_comp {M N P} f g := by
    obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
    obtain ⟨d,rfl⟩ := ofEquivalence_surjective g
    exact hom_ext fun X => NatTrans.congr_app (congrArg Iso.hom
      (M.property.translation.changeIso_trans N.property.translation P.property.translation e d)) X

local notation "T" => transportFunctor k C

theorem transportFunctor_map (e : BimoduleCategoryEquivalence C C M.val.carrier N.val.carrier) :
    natTrans ((T).map (ofEquivalence e)) =
      (M.property.translation.changeIso N.property.translation e).hom := rfl

instance transportFunctor_faithful : (T).Faithful where
  map_injective {M N} f g h := by
    suffices t : f ≫ inv g = 𝟙 M by
      exact (cancel_mono (inv g)).mp (t.trans (IsIso.hom_inv_id g).symm)
    have a : (T).map (f ≫ inv g) = 𝟙 _ := by
      rw [Functor.map_comp,h,← Functor.map_comp,IsIso.hom_inv_id,CategoryTheory.Functor.map_id]
    obtain ⟨e,j⟩ := ofEquivalence_surjective (f ≫ inv g)
    rw [← j] at a ⊢
    have te : M.property.translation.changeIso M.property.translation e = Iso.refl _ :=
      Iso.ext (congrArg natTrans a)
    have p := M.property.translation.changeIso_preservedBy M.property.translation e
    have q := M.property.translation.changeIso_preservedBy M.property.translation
      (BimoduleCategoryEquivalence.refl C C M.val.carrier)
    have eq : reindexTranslation M.property.translation
          (M.property.translation.changeIso M.property.translation e) =
        reindexTranslation M.property.translation (M.property.translation.changeIso
          M.property.translation (BimoduleCategoryEquivalence.refl C C M.val.carrier)) := by
      congr 1
      exact te.trans M.property.translation.changeIso_refl.symm
    rw [eq] at p
    exact (ofEquivalence_eq_iff _ _).mpr (M.property.translation_equivalence_unique p q)

instance transportFunctor_full : (T).Full where
  map_surjective {M N} f := by
    let a : transport M ≅ transport N := asIso (natTrans f)
    let : a.hom.IsMonoidal := f.iso.hom.hom.isMonoidal
    obtain ⟨e⟩ := equivalent_of_transport M N ⟨a,inferInstance⟩
    obtain ⟨J,h⟩ := M.property.exists_equivalence_preserving M.property.translation
      (reindexTranslation N.property.translation a) e
    refine ⟨ofEquivalence J,hom_ext fun X => ?_⟩
    exact NatTrans.congr_app (congrArg Iso.hom
      (M.property.translation.changeIso_unique N.property.translation J a h)) X

instance transportFunctor_essSurj : (T).EssSurj where
  mem_essImage F := by
    let E := BraidedAut.toLinear (MonoidalOpposite.mop F)
    obtain ⟨A,h⟩ := MoritaModule.transport_surjective E
    let M := A.invertibleRepresentative
    have i := transport_iso M A (BimoduleCategoryEquivalence.refl C C A.carrier)
    obtain ⟨e,he⟩ := MonoidallyIsomorphic.trans (G := A.transport.equiv.functor)
      (MonoidallyIsomorphic.symm i) h
    exact ⟨M,⟨BraidedEquivalenceGroupoid.isoMk e he⟩⟩

instance transportFunctor_isEquivalence : (T).IsEquivalence where

def transportEquivalence : BrauerPicard k C ≌ Transports k C := (T).asEquivalence

end CatLib.BrauerPicard
