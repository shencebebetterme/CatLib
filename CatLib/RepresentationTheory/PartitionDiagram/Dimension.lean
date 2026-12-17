/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:50:18 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.RetractPairing

/-! # The trace on the additive and idempotent envelope

Take the sum of the closures of the diagonal entries of an endomorphism.
Cyclicity makes this formula independent of the presentation. In
particular the dimension of a summand is the closure of its projector.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory Limits Idempotents
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] {t : k}

/-- The additive extension of diagram closure. -/
def envelopeTrace (V : DeligneRep t) : (V ⟶ V) →ₗ[k] k where
  toFun f := ∑ i : V.X.ι, close t (f.f i i)
  map_add' f g := by
    change (∑ i, close t (f.f i i + g.f i i)) = _
    simp only [map_add,Finset.sum_add_distrib]
  map_smul' c f := by
    change (∑ i, close t (c • f.f i i)) = c • _
    simp only [map_smul,Finset.smul_sum]

def dimension (V : DeligneRep t) : k := envelopeTrace V (𝟙 V)

theorem envelopeTrace_rows (X : Row t) (f : (rows t).obj X ⟶ (rows t).obj X) :
    envelopeTrace _ f = rowTrace X f := by
  obtain ⟨g,rfl⟩ := (rows t).map_surjective f
  rw [trace_map]
  change (∑ _ : PUnit, close t g) = _
  simp

variable [CharZero k]

theorem envelopeTrace_cyclic {V W : DeligneRep t} (f : V ⟶ W) (g : W ⟶ V) :
    envelopeTrace V (f ≫ g) = envelopeTrace W (g ≫ f) := by
  change (∑ i : V.X.ι, close t ((f.f ≫ g.f) i i)) = ∑ j : W.X.ι, close t ((g.f ≫ f.f) j j)
  simp only [Mat_.comp_apply,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => close_cyclic t _ _

theorem dimension_retract {X : Row t} {V : DeligneRep t} (r : Retract V ((rows t).obj X)) :
    dimension V = rowTrace X (r.r ≫ r.i) := by
  rw [dimension,← r.retract,envelopeTrace_cyclic,envelopeTrace_rows]

theorem dimension_iso {V W : DeligneRep t} (e : V ≅ W) : dimension V = dimension W := by
  rw [dimension,← e.hom_inv_id,envelopeTrace_cyclic,e.inv_hom_id,dimension]

theorem dimension_split {V : DeligneRep t} {ι : Type} [Fintype ι] {W : ι → DeligneRep t}
    (a : ∀ i, V ⟶ W i) (b : ∀ i, W i ⟶ V) (h : ∑ i, a i ≫ b i = 𝟙 V) :
    dimension V = ∑ i, envelopeTrace (W i) (b i ≫ a i) := by
  rw [dimension,← h,map_sum]
  exact Finset.sum_congr rfl fun i _ => envelopeTrace_cyclic _ _

theorem dimension_sum {V : DeligneRep t} {ι : Type} [Fintype ι] {W : ι → DeligneRep t}
    (a : ∀ i, V ⟶ W i) (b : ∀ i, W i ⟶ V) (h : ∑ i, a i ≫ b i = 𝟙 V)
    (s : ∀ i, b i ≫ a i = 𝟙 (W i)) : dimension V = ∑ i, dimension (W i) := by
  rw [dimension_split a b h]
  simp only [s,dimension]

omit [CharZero k] in
/-- Every object is a retract of a finite sum of rows. -/
theorem row_resolution (Z : DeligneRep t) :
    ∃ (a : ∀ i : Z.X.ι, Z ⟶ (rows t).obj (Z.X.X i))
      (b : ∀ i : Z.X.ι, (rows t).obj (Z.X.X i) ⟶ Z), ∑ i, a i ≫ b i = 𝟙 Z := by
  let V := fun i => (rows t).obj (Z.X.X i)
  let e : (toKaroubi (Mat_ (Row t))).obj Z.X ≅ ⨁ V :=
    Mat_.additiveObjIsoBiproduct (toKaroubi (Mat_ (Row t))) Z.X
  refine ⟨fun i => Z.retract.i ≫ e.hom ≫ biproduct.π V i,
    fun i => biproduct.ι V i ≫ e.inv ≫ Z.retract.r,?_⟩
  simp only [Category.assoc,← Preadditive.comp_sum]
  have aux : (∑ i, biproduct.π V i ≫ biproduct.ι V i ≫ e.inv ≫ Z.retract.r) =
      (∑ i, biproduct.π V i ≫ biproduct.ι V i) ≫ e.inv ≫ Z.retract.r := by
    simp only [Preadditive.sum_comp,Category.assoc]
  rw [aux,biproduct.total,Category.id_comp,e.hom_inv_id_assoc,Z.retract.retract]

end CatLib.PartitionDiagram
