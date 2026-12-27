/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:51:24 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FieldBraiding
public import CatLib.FusionCategory.Grothendieck.TableDimension
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Resize

/-! # Fusion tables over a countable field of coefficients -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Semisimple AlgebraicFrame
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u

/-- A countable algebraically closed field of characteristic zero can be
taken in the bottom universe, together with an explicit isomorphism. -/
theorem FusionCategory.exists_small_fieldEquiv (K : Type*) [Field K]
    [IsAlgClosed K] [CharZero K] [Countable K] :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L), Nonempty (L ≃+* K) := by
  let L := Shrink.{0} K
  let e := (equivShrink.{0} K).symm
  let := e.field
  let f : L ≃+* K := e.ringEquiv
  let : IsAlgClosed L := ⟨fun p => by
    have h := (IsAlgClosed.splits (p.map f.toRingHom)).map f.symm.toRingHom
    rwa [Polynomial.map_map, show f.symm.toRingHom.comp f.toRingHom = RingHom.id L from
      f.symm_comp, Polynomial.map_id] at h⟩
  let : CharZero L := ⟨fun m n h => Nat.cast_injective (R := K)
    ((map_natCast f m).symm.trans ((congrArg f h).trans (map_natCast f n)))⟩
  exact ⟨L,inferInstance,inferInstance,inferInstance,⟨f⟩⟩

/-- Change the scalar field by an isomorphism. The abelian and monoidal
structures and the Frobenius–Perron dimension are definitionally unchanged. -/
@[instance_reducible] def FusionCategory.reindexField (K : Type*) [Field K]
    (C : Type*) [Category* C] [FusionCategory K C] {L : Type*} [Field L]
    (f : L ≃+* K) : FusionCategory L C := by
  have length := LocallyFinite.finite_length (k := K) (C := C)
  have semi := IsMultifusionCategory.semisimple (k := K) (C := C)
  have units := IsTensorCategory.unit_scalars (k := K) (C := C)
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := K)
  let : Linear L C := {
    homModule X Y := Module.compHom (X ⟶ Y) f.toRingHom
    smul_comp _ _ _ r x y := Linear.smul_comp _ _ _ (f r) x y
    comp_smul _ _ _ x r y := Linear.comp_smul _ _ _ x (f r) y }
  let : IsMultitensorCategory L C := {
    hom_finite := fun X Y => Module.Finite.of_basis
      ((Module.finBasis K (X ⟶ Y)).mapCoeffs f.symm (fun a x => by
        change f (f.symm a) • x = a • x
        rw [f.apply_symm_apply]))
    finite_length := length
    whiskerLeft_smul := fun X _ _ a b => MonoidalLinear.whiskerLeft_smul X (f a) b
    smul_whiskerRight := fun a _ _ b X => MonoidalLinear.smul_whiskerRight (f a) b X }
  let := IsFusionCategory.ofSemisimple L C semi (units.comp f.bijective)
  exact FusionCategory.ofExisting L C

namespace AlgebraicTensorCoordinates
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]

/-- Algebraic coordinates are already defined over the relative algebraic
closure of the prime field, including the inverse coherence maps. -/
theorem definedOver_algebraicClosure (P : AlgebraicTensorCoordinates k C) :
    P.DefinedOver (algebraicClosure ℚ k) := by
  refine ⟨P.unit.defined_id,fun i j => (P.binary i j).defined_id,?_,?_,?_⟩
  · intro i j l
    have h := P.assoc (simple k i) (simple k j) (simple k l)
    exact ⟨h,h.inv⟩
  · intro i
    have h := P.left (simple k i)
    exact ⟨h,h.inv⟩
  · intro i
    have h := P.right (simple k i)
    exact ⟨h,h.inv⟩

/-- Simple labels on the field of definition, with their specified
representatives. The same comparison is used for braided descent. -/
theorem DefinedOver.exists_labelIso {P : AlgebraicTensorCoordinates k C}
    {K : IntermediateField ℚ k} [IsAlgClosed K] (h : P.DefinedOver K) :
    letI := h.fusion
    ∃ a : SimpleClass C ≃ SimpleClass (Framed K C),
      ∀ i : SimpleClass C, Nonempty ((a i).rep ≅ Framed.simple K C i) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := h.fusion
  let := h.monoidalPreadditive
  let e := equivShrink.{u} (SimpleClass C)
  let d := Framed.reindex (Framed.generators K C) e.symm
  let F := Mat_.equivalenceSelfOfHasFiniteBiproducts (Framed K C)
  let a := e.trans (d.simpleEquiv.trans (SimpleClass.equivOfEquivalence F))
  refine ⟨a, fun i => ⟨?_⟩⟩
  exact
    SimpleClass.mapRepIso F.functor (d.simpleEquiv (e i)) ≪≫
      F.functor.mapIso (d.repIso (e i)) ≪≫ F.counitIso.app _ ≪≫
      eqToIso (congrArg (Framed.simple K C) (e.symm_apply_apply i))

set_option maxHeartbeats 1500000 in
/-- Restricting the matrix entries to a field of definition preserves the
simple classes and their multiplication, hence the global FP dimension. -/
theorem DefinedOver.labels_globalFPDim {P : AlgebraicTensorCoordinates k C}
    {K : IntermediateField ℚ k} [IsAlgClosed K] (h : P.DefinedOver K) :
    letI := h.fusion
    ∃ a : SimpleClass C ≃ SimpleClass (Framed K C),
      (∀ {n : ℕ} (b : Fin n ≃ SimpleClass C), categoryTable K (b.trans a) = categoryTable k b) ∧
      fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := Framed K C) K := by
  let := h.fusion
  let := h.monoidalPreadditive
  obtain ⟨a,iso⟩ := h.exists_labelIso
  let rep := fun i => (iso i).some
  have table {n : ℕ} (b : Fin n ≃ SimpleClass C) : categoryTable K (b.trans a) = categoryTable k b := by
    funext i j l
    exact (Linear.homCongr K (rep (b l)) (rep (b i) ⊗ᵢ rep (b j))).finrank_eq.trans
      (Framed.finrank _ _)
  refine ⟨a,table,?_⟩
  let := SimpleClass.fintype k C
  let b := (Fintype.equivFin (SimpleClass C)).symm
  rw [← categoryTable_globalFPDim k b, ← table b, categoryTable_globalFPDim K (b.trans a)]

end AlgebraicTensorCoordinates

/-- Reindexing the scalar field by an isomorphism preserves Hom dimensions. -/
theorem FusionCategory.finrank_reindexField {K : Type*} [Field K]
    {C : Type*} [Category* C] [FusionCategory K C] {L : Type*} [Field L]
    (f : L ≃+* K) (X Y : C) :
    let n := Module.finrank K (X ⟶ Y)
    letI := reindexField K C f
    Module.finrank L (X ⟶ Y) = n := by
  let V := (X ⟶ Y)
  let b := @Module.Basis.mapCoeffs _ K V _ _ _ (Module.finBasis K V) L _ (Module.compHom V f.toRingHom)
    f.symm (fun x v => by
      change f (f.symm x) • v = x • v
      rw [f.apply_symm_apply])
  exact (@Module.finrank_eq_card_basis _ _ _ _ (Module.compHom V f.toRingHom) _ _ _ b).trans
    (Fintype.card_fin _)

/-- An isomorphism of fields does not change the fusion table. -/
theorem FusionCategory.categoryTable_reindexField {K : Type*} [Field K]
    {C : Type*} [Category* C] [FusionCategory K C] {L : Type*} [Field L]
    (f : L ≃+* K) {n : ℕ} (a : Fin n ≃ SimpleClass C) :
    let t := categoryTable K a
    letI := reindexField K C f
    categoryTable L a = t := by
  funext i j r
  exact finrank_reindexField f _ _

set_option maxHeartbeats 1800000 in
/-- Realize the numbered fusion table over an algebraically closed field in
the lowest universe, regardless of the size of the initial field. -/
theorem FusionCategory.exists_small_field_table (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] {n : ℕ} (b : Fin n ≃ SimpleClass C) :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L)
      (D : Type (u+1)) (_ : Category.{u} D) (_ : FusionCategory L D)
      (d : Fin n ≃ SimpleClass D), categoryTable k b = categoryTable L d := by
  obtain ⟨M,cat,fus,e,lin,⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  let := Functor.additive_of_preserves_binary_products e.functor
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates k M
  let K := algebraicClosure ℚ k
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  let : Countable K := by
    change Set.Countable (algebraicClosure ℚ k : Set k)
    exact (Algebraic.countable ℚ k).mono fun _ h => mem_algebraicClosure_iff.mp h
  let h := P.definedOver_algebraicClosure
  let := h.fusion
  obtain ⟨a,table,_⟩ := h.labels_globalFPDim
  obtain ⟨L,field,zero,closed,⟨f⟩⟩ := FusionCategory.exists_small_fieldEquiv K
  let m := b.trans (SimpleClass.equivOfEquivalence e)
  exact ⟨L,field,closed,zero,Framed K M,inferInstance,reindexField K (Framed K M) f,m.trans a,
    (categoryTable_of_equivalence e b).symm.trans
      ((table m).symm.trans (categoryTable_reindexField f (m.trans a)).symm)⟩

end CatLib
