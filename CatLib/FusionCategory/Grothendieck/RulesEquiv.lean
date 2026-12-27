/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 11:47:30 +08:00
-/
module

public import CatLib.FusionCategory.EssentialImage
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import CatLib.FusionCategory.Grothendieck.TableDimension

/-! # Equivalence of fusion rules and restriction to fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 700000
variable (k : Type*) [Field k] [IsAlgClosed k]
  (C D : Type*) [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]

/-- A unit-preserving bijection of simple labels that matches every fusion coefficient. -/
structure FusionRulesEquiv where
  labels : SimpleClass C ≃ SimpleClass D
  unit : labels (fusionUnitClass k) = fusionUnitClass k
  multiplicity : ∀ i j t : SimpleClass C, fusionMultiplicity k i.rep j.rep t.rep =
    fusionMultiplicity k (labels i).rep (labels j).rep (labels t).rep

namespace FusionRulesEquiv
variable {k C D} {E : Type*} [Category* E] [FusionCategory k E] (r : FusionRulesEquiv k C D)

/-- Relabeling the entire multiplication tensor forces preservation
of the unit, so it is equivalent to a fusion-rule equivalence. -/
theorem nonempty_iff_relabels :
    Nonempty (FusionRulesEquiv k C D) ↔
      FusionTable.Relabels (categoryRule k C) (categoryRule k D) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.labels, e.multiplicity⟩
  · rintro ⟨p,hp⟩
    refine ⟨⟨p, ?_, hp⟩⟩
    let := SimpleClass.fintype k C
    let := SimpleClass.fintype k D
    classical
    let y := fusionUnitClass (C := D) k
    have h := hp (fusionUnitClass k) (p.symm y) (p.symm y)
    rw [(categoryFusionSystem k).one_left, ite_eq_left rfl,
      p.apply_symm_apply, (categoryFusionSystem k).one_right] at h
    exact of_not_not fun hn => one_ne_zero (h.trans (ite_eq_right hn))

def symm : FusionRulesEquiv k D C where
  labels := r.labels.symm
  unit := r.labels.symm_apply_eq.mpr r.unit.symm
  multiplicity i j t := by rw [r.multiplicity]; simp

def trans (s : FusionRulesEquiv k D E) : FusionRulesEquiv k C E where
  labels := r.labels.trans s.labels
  unit := by simp [r.unit,s.unit]
  multiplicity i j t := (r.multiplicity i j t).trans (s.multiplicity _ _ _)

def pull (S : ClosedSimpleClasses k D) : ClosedSimpleClasses k C :=
  .ofTensorClosed k (fun i => S.mem (r.labels i)) (by rw [r.unit]; exact S.unit)
    (fun i j t hi hj nz => S.mul _ _ _ hi hj (by rwa [← r.multiplicity]))

/-- The lattice of fusion subcategories depends only on the fusion rules.
The order isomorphism sends a closed set to its inverse image on labels. -/
def subcategories : ClosedSimpleClasses k D ≃o ClosedSimpleClasses k C := by
  let e := r.labels
  refine ⟨⟨r.pull, r.symm.pull, ?_, ?_⟩, ?_⟩
  · intro S
    apply SetLike.ext
    intro i
    change S.mem (e (e.symm i)) ↔ S.mem i
    rw [e.apply_symm_apply]
  · intro T
    apply SetLike.ext
    intro i
    change T.mem (e.symm (e i)) ↔ T.mem i
    rw [e.symm_apply_apply]
  · intro S T
    constructor
    · intro le j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      exact @le i hj
    · exact fun le i hi => @le (e i) hi

include r in
theorem globalFPDim : fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k := by
  let := SimpleClass.fintype k C
  let e := (Fintype.equivFin (SimpleClass C)).symm
  have table : categoryTable k e = categoryTable k (e.trans r.labels) :=
    funext fun i => funext fun j => funext fun t => r.multiplicity (e i) (e j) (e t)
  rw [← categoryTable_globalFPDim k e, table, categoryTable_globalFPDim]

/-- Restrict a fusion-rule bijection to corresponding full subcategories. -/
def restrict [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] (S : ClosedSimpleClasses k C) (T : ClosedSimpleClasses k D)
    (h : S = r.pull T) : FusionRulesEquiv k S.Category T.Category := by
  subst S
  let A := r.pull T
  let e := (A.simpleEquiv.trans (r.labels.subtypeEquiv (p := A.mem) (q := T.mem)
    (fun _ => Iff.rfl))).trans T.simpleEquiv.symm
  have he (i) : (T.simpleEquiv (e i)).val = r.labels (A.simpleEquiv i).val := by simp [e]
  refine ⟨e,T.simpleEquiv.injective (Subtype.ext ?_),?_⟩
  · rw [he,A.unit_label,T.unit_label,r.unit]
  · intro i j t
    rw [A.multiplicity,T.multiplicity,he,he,he,r.multiplicity]

variable (k) (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] (ff : F.FullyFaithful)

omit [IsAlgClosed k] in
include ff in
theorem map_multiplicity {i j t : SimpleClass C} {X Y Z : D}
    (a : X ≅ F.obj i.rep) (b : Y ≅ F.obj j.rep) (c : Z ≅ F.obj t.rep) :
    fusionMultiplicity k i.rep j.rep t.rep = fusionMultiplicity k X Y Z := by
  let := ff.full
  let := ff.faithful
  let l : (t.rep ⟶ i.rep ⊗ j.rep) ≃ₗ[k] (Z ⟶ X ⊗ Y) :=
    (LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective,F.map_surjective⟩).trans
      (Linear.homCongr k c.symm ((Functor.Monoidal.μIso F _ _).symm ≪≫ (a.symm ⊗ᵢ b.symm)))
  exact l.finrank_eq

def ofEquivalence (L : C ≌ D) [L.functor.Additive] [L.functor.Linear k] [L.functor.Monoidal] :
    FusionRulesEquiv k C D where
  labels := SimpleClass.equivOfEquivalence L
  unit := by
    let e := SimpleClass.equivOfEquivalence L
    have a : (e (fusionUnitClass k)).rep ≅ (fusionUnitClass k).rep :=
      SimpleClass.mapRepIso L.functor _ ≪≫ L.functor.mapIso (fusionUnitClassRepIso k) ≪≫
      (Functor.Monoidal.εIso L.functor).symm ≪≫ (fusionUnitClassRepIso k).symm
    simpa [e] using SimpleClass.of_eq_iff.mpr ⟨a⟩
  multiplicity i j t := map_multiplicity k L.functor L.fullyFaithfulFunctor
    (SimpleClass.mapRepIso _ _) (SimpleClass.mapRepIso _ _) (SimpleClass.mapRepIso _ _)


/-- Identify the rules of the source of an embedding with those of its full image. -/
def ofImage [Fintype (SimpleClass D)] : FusionRulesEquiv k C (FusionImage.classes k F ff).Category := by
  let S := FusionImage.classes k F ff
  have h (X : C) : S.property (F.obj X) := (FusionImage.property k F ff _).mpr (F.obj_mem_essImage X)
  let L := S.property.lift F h
  let : L.Monoidal := monoidalLift S.property F h
  let : L.Additive := ⟨fun {_ _ _ _} => S.property.hom_ext F.map_add⟩
  let : L.Linear k := ⟨fun f c => S.property.hom_ext (F.map_smul c f)⟩
  let ll : L.FullyFaithful :=
    { preimage := fun f => ff.preimage f.hom
      map_preimage := fun f => S.property.hom_ext (ff.map_preimage f.hom)
      preimage_map := fun f => ff.preimage_map f }
  let := ll.full
  let := ll.faithful
  let : L.EssSurj := ⟨fun Y => by
    obtain ⟨X,⟨e⟩⟩ := (FusionImage.property k F ff _).mp Y.property
    exact ⟨X,⟨S.property.isoMk e⟩⟩⟩
  let : L.IsEquivalence := {}
  let : L.asEquivalence.functor.Additive := (inferInstance : L.Additive)
  let : L.asEquivalence.functor.Linear k := (inferInstance : L.Linear k)
  let : L.asEquivalence.functor.Monoidal := (inferInstance : L.Monoidal)
  exact ofEquivalence k L.asEquivalence

end FusionRulesEquiv
end CatLib
