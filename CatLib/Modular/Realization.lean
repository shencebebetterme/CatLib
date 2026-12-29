/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:26:20 +08:00
-/
module

public import CatLib.Modular.DatumOfRibbon
public import CatLib.Modular.Verlinde
import CatLib.Modular.CategoricalDimensionQuotient

/-! # Recognizing a categorification from joint modular data

Matching the vacuum and the two matrices suffices. Nonsingularity recovers
modularity, and evaluation at all Hopf-link characters proves that the
integral basis correspondence is multiplicative. In particular, a model
need not be supplied with an independent computation of its fusion ring.
The diagonal convention is that of `ModularDatum`: T is the inverse twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false

universe u
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
    {C : Type*} [Category* C]

/-- Realization in a braided fusion category, with all basis, matrix and
ribbon data as in `ModularDatum.Categorification`. -/
def IsRealizable {k : Type u} [Field k] (D : ModularDatum k I) : Prop :=
  ∃ (C : Type (u + 1)) (_ : Category.{u} C) (_ : BraidedFusionCategory k C),
    Nonempty (D.Categorification C)

section
variable [IsAlgClosed k] [BraidedFusionCategory k C] {D : ModularDatum k I}

/-- The inverse diagonal entries of a categorified datum are the twists. -/
theorem Categorification.twistScalar_eq (Q : D.Categorification C) (i : I) :
    twistScalar k Q.ribbon (Q.indices i) = (↑(D.T i)⁻¹ : k) :=
  smul_left_injective k (id_nonzero (Q.indices i).rep)
    ((twistScalar_smul_id k Q.ribbon (Q.indices i)).trans (Q.twist_eq i))

variable [CharZero k] (D : ModularDatum k I) (r : RibbonStructure C)
    (e : I ≃ SimpleClass C) (hu : e D.vacuum = fusionUnitClass k)
    (hs : ∀ i j, r.sMatrix k (e i) (e j) = D.S i j)
    (ht : ∀ i, twistScalar k r (e i) = (↑(D.T i)⁻¹ : k))

/-- A matching S-matrix recovers the integral fusion ring under the given
bijection of labels. Matching T then gives the full categorification. -/
def categorificationOfMatrices : D.Categorification C := by
  let := Fintype.ofEquiv I e
  have hm : r.IsModular k := by
    refine r.isModular_of_scaled_sMatrix k e (a := 1) ?_ D.invertible_S
    rw [one_smul]
    exact Matrix.ext hs
  let L := D.based.basis.equiv (simpleBasis k) e
  have hb (i : I) : L (D.based.basis i) = GrothendieckRing.of (e i).rep :=
    (D.based.basis.equiv_apply i (simpleBasis k) e).trans (simpleBasis_apply k _)
  have hrow (i j : I) :
      normalizedRowMap k r (L (D.based.basis i)) (e j) = (D.based.basis i).val j := by
    rw [hb, normalizedRowMap_simple, ← hu, hs, hs, D.basis_apply]
  have eval (x : D.rowRing) (j : I) : normalizedRowMap k r (L x) (e j) = x.val j := by
    change _ = D.columnCharacter j x
    rw [← D.based.basis.sum_repr x]
    simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply, hrow,
      columnCharacter_basis, D.basis_apply]
  refine { ringEquiv := { L.toAddEquiv with map_mul' := ?_ }
           indices := e
           on_basis := hb
           ribbon := r
           modular := hm
           sMatrix_eq := hs
           twist_eq := fun i => ?_ }
  · intro x y
    change L (x * y) = L x * L y
    apply normalizedRowMap_injective k r hm
    funext t
    obtain ⟨j, rfl⟩ := e.surjective t
    rw [map_mul (normalizedRowMap k r), Pi.mul_apply, eval, eval, eval]
    rfl
  · rw [← ht, twistScalar_smul_id]

end

/-- Joint recognition in a chosen complex braided fusion category.
The conditions on the right mention neither modularity nor a ring map. -/
theorem categorification_iff_matrices [BraidedFusionCategory ℂ C] (D : ModularDatum ℂ I) :
    Nonempty (D.Categorification C) ↔
      ∃ (r : RibbonStructure C) (e : I ≃ SimpleClass C),
        e D.vacuum = fusionUnitClass ℂ ∧
        (∀ i j, r.sMatrix ℂ (e i) (e j) = D.S i j) ∧
        ∀ i, twistScalar ℂ r (e i) = (↑(D.T i)⁻¹ : ℂ) := by
  constructor
  · rintro ⟨Q⟩
    let := Fintype.ofEquiv I Q.indices
    exact ⟨Q.ribbon, Q.indices, ModularDimension.vacuum_label Q, Q.sMatrix_eq, Q.twistScalar_eq⟩
  · rintro ⟨r,e,hu,hs,ht⟩
    exact ⟨D.categorificationOfMatrices r e hu hs ht⟩

end CatLib.ModularDatum
