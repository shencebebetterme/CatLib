/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:28:49 +08:00
-/
module

public import CatLib.Modular.Transitive.SuperFactorization
public import CatLib.TensorCategory.Pivotal.PairingNorm
public import CatLib.FusionCategory.Center.PivotalDimensionSquare

/-! # Tensor embeddings between factors over the fermion -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option maxHeartbeats 1100000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
attribute [local instance] subBraided subLabels
set_option backward.isDefEq.respectTransparency false
omit [Fintype (SimpleClass C)] in
theorem ribbon_square (r : RibbonStructure C) (i : L) :
    squaredNormOfIso ℂ (r.toBraidingTwist.toPivotal.iso.app i.rep) =
      ribbonSimpleDimension r i ^ 2 := by
  let p := r.toBraidingTwist.toPivotal
  have dual : pivotalDimension ℂ p (i.repᘁ : C) = pivotalDimension ℂ p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (r.isSpherical i.rep).symm
  rw [squaredNorm_pivotal,dual,sq]

theorem OddLine.flip_mem (B : OddLine C) {A : Sub} (a : Z ≤ A) {i : L} (hi : i ∈ A) :
    B.flip i ∈ A := by
  apply (A.simple_rep _).mp
  have f := a ((B.transparent B.f).mpr (.inr rfl))
  exact A.property.prop_of_iso (B.rep i).symm
    (ObjectProperty.prop_tensor ((A.simple_rep _).mpr f) ((A.simple_rep _).mpr hi))

/-- Between subcategories containing the fermion, the existence of a fully
faithful linear tensor functor implies literal inclusion of simple classes. -/
theorem SuperAction.le_of_embedding (h : SuperAction r) {P Q : Sub} (q : Z ≤ Q)
    (F : P.Category ⥤ Q.Category) [F.Monoidal] [F.Linear ℂ] [F.Additive] (ff : F.FullyFaithful) : P ≤ Q := by
  intro i hi
  obtain ⟨j,e⟩ := P.simpleEquiv.surjective ⟨i,hi⟩
  let Y := F.obj j.rep
  let := FusionImage.simple ℂ F ff j.rep
  let := Q.simple_underlying Y
  let l := SimpleClass.of Y.obj
  have ly : l ∈ Q := (Q.simple_rep l).mp (Q.property.prop_of_iso
    (SimpleClass.repOfIso Y.obj).symm Y.property)
  let p := r.toBraidingTwist.toPivotal
  let t := (P.restrictRibbon r).toBraidingTwist.toPivotal.iso.app j.rep
  let : Simple (P.property.ι.obj j.rep) := P.simple_underlying j.rep
  let : Simple ((F ⋙ Q.property.ι).obj j.rep) := Q.simple_underlying Y
  have eq : d i ^ 2 = d l ^ 2 := by
    rw [← show (P.simpleEquiv j).val = i from congrArg Subtype.val e,← ribbon_square,← ribbon_square]
    exact (squaredNormOfIso_congr ℂ (P.underlyingRepIso j) _ (p.iso.app _)).trans
      ((squaredNormOfIso_map ℂ (X := j.rep) P.property.ι t (p.iso.app _)).trans
        (((squaredNormOfIso_map ℂ (X := j.rep) (F ⋙ Q.property.ι) t (p.iso.app Y.obj))).symm.trans
          (squaredNormOfIso_congr ℂ (SimpleClass.repOfIso Y.obj) _ (p.iso.app Y.obj)).symm))
  let B := OddLine.ofCenter h.slight.some
  rcases h.move.squares B eq.symm with a|a
  · exact a ▸ ly
  · exact a ▸ B.flip_mem q ly

theorem SuperAction.inequivalent (h : SuperAction r) {P Q : Sub} (p : SSimple P)
    (q : SSimple Q) (ne : P ≠ Q) (F : P.Category ⥤ Q.Category) [F.Monoidal] [F.Linear ℂ] [F.Additive] :
    ¬ Nonempty F.FullyFaithful := by
  rintro ⟨ff⟩
  exact ne ((q.2 P p.1.le (h.le_of_embedding q.1.le F ff)).resolve_left p.1.ne')
end CatLib.Transitive
