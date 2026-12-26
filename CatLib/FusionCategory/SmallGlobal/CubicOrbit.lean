/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:06:29 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicSkein
public import CatLib.FusionCategory.Braid.Tower.Recognition
public import CatLib.FusionCategory.SmallGlobal.CubicData
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.Modular.MugerCriterion

/-! # Categorical uniqueness up to Galois action in dimension nine -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
variable {C D : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    [Category.{0} D] [BraidedFusionCategory ℂ D]
    {r : RibbonStructure C} {r' : RibbonStructure D}

@[instance_reducible] def conjugate (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C]
    (σ : ℂ ≃+* ℂ) : BraidedFusionCategory ℂ C :=
  { toFusionCategory := FusionCategory.conjugate σ, braided := inferInstance }

theorem conjugate_twist (σ : ℂ ≃+* ℂ) (i : SimpleClass C) :
    let w := twistScalar ℂ r i
    letI := conjugate C σ
    twistScalar ℂ r i = σ w := by
  let w := twistScalar ℂ r i
  have e := twistScalar_smul_id ℂ r i
  have val : σ.symm (σ w) • 𝟙 i.rep = r.θ.hom.app i.rep := by rw [σ.symm_apply_apply]; exact e
  let := conjugate C σ
  exact smul_left_injective ℂ (id_nonzero i.rep) ((twistScalar_smul_id ℂ r i).trans val.symm)

theorem Table.conjugate_exists (U : Table r) (σ : ℂ ≃+* ℂ) :
    let w := twistScalar ℂ r (U.B 0)
    letI := conjugate C σ
    ∃ V : Table r, twistScalar ℂ r (V.B 0) = σ w := by
  have nd := r.isModular_iff_isMugerNondegenerate.mp U.modular
  have eq := conjugate_twist (r:=r) σ (U.B 0)
  have mat (i j : SimpleClass C) :
      let a := r.sMatrix ℂ i j
      letI := conjugate C σ
      r.sMatrix ℂ i j = σ a := by
    have h := congrArg σ (r.sMatrix_apply ℂ i j).symm
    have u := conjugate_unit_scalar σ (r.trace (doubleBraiding i.rep j.rep).hom)
    letI := conjugate C σ
    exact (r.sMatrix_apply ℂ i j).trans (u.trans h)
  have sg (i) : σ (sign i) = sign i := by fin_cases i <;> simp [sign]
  obtain ⟨_,A,B,bij,unit,q,da,db,aa,ab,bb,sm,step,cubic⟩ := U
  have qa (i j) := (mat (A i) (A j)).trans
    ((congrArg σ (aa i j)).trans (show σ (sign i * sign j) = sign i * sign j by rw [map_mul,sg,sg]))
  have qb (i j) := (mat (A i) (B j)).trans
    ((congrArg σ (ab i j)).trans (show σ (sign i * q (i+j)) = sign i * σ (q (i+j)) by rw [map_mul,sg]))
  have qc (i j) := (mat (B i) (B j)).trans ((congrArg σ (bb i j)).trans (map_one σ))
  let := conjugate C σ
  have e : A 0 = fusionUnitClass ℂ := unit
  refine ⟨{
    modular := r.isModular_iff_isMugerNondegenerate.mpr nd
    A := A
    B := B
    bij := bij
    unit := e
    q := fun i => σ (q i)
    da := fun i => ?_
    db := fun i => ?_
    aa := qa
    ab := qb
    bb := qc
    sm := by rw [← map_add,← map_add,sm,map_zero]
    step := fun i => by rw [step,map_sub,map_pow,map_ofNat]
    cubic := fun i => by simpa [map_ofNat] using congrArg σ (cubic i)
  },eq⟩
  · have v := qa 0 i
    erw [e,sMatrix_vacuum_over ℂ r,show sign 0 = 1 by rfl,one_mul] at v
    exact v
  have v := qb 0 i
  erw [e,sMatrix_vacuum_over ℂ r,show sign 0 = 1 by rfl,one_mul,zero_add] at v
  exact v

private theorem recognize {p q : Parameters} {X : C} {Y : D} [Simple X] [Simple Y]
    (u : Skein p X) (v : Skein q Y) (l : u.Spans) (m : v.Spans)
    (h : Covers (tower X 4)) (g : Covers (tower Y 4)) (eq : p = q) :
    Nonempty (LinearBraidedEquivalence ℂ C D) := by
  subst q
  obtain ⟨F,fl,⟨fb⟩⟩ := BraidTower.recognition l m h g
  let : F.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨⟨F⟩⟩

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
theorem Table.equivalent (T : Table r) (U : Table r')
    (h : twistScalar ℂ r (T.B 0) = twistScalar ℂ r' (U.B 0)) :
    Nonempty (LinearBraidedEquivalence ℂ C D) :=
  recognize T.skein U.skein T.spans U.spans T.covers U.covers (congrArg parameters h)

open Polynomial

theorem Table.orbit (T : Table r) (U : Table r') :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := conjugate D σ.toRingEquiv; Nonempty (LinearBraidedEquivalence ℂ C D) := by
  let x := twistScalar ℂ r (T.B 0)
  let y := twistScalar ℂ r' (U.B 0)
  obtain ⟨σ,h⟩ := exists_complex_lift_of_minpoly_root (U.primitive.isIntegral (by decide))
    (show aeval x (minpoly ℤ y) = 0 by
      rw [← cyclotomic_eq_minpoly U.primitive (by decide),cyclotomic_eq_minpoly T.primitive (by decide)]
      exact minpoly.aeval ..)
  refine ⟨σ,?_⟩
  obtain ⟨V,hv⟩ := U.conjugate_exists σ.toRingEquiv
  let := conjugate D σ.toRingEquiv
  exact T.equivalent V (hv.trans h).symm

/-- Any two nonpointed premodular categories of categorical dimension nine
are braided equivalent after conjugating the complex scalar action. -/
theorem single_orbit (h : (∑ i, ribbonSimpleDimension r i ^ 2) = 9)
    (g : (∑ j, ribbonSimpleDimension r' j ^ 2) = 9) (l : ¬ IsPointedTensorCategory (C:=C))
    (m : ¬ IsPointedTensorCategory (C:=D)) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := conjugate D σ.toRingEquiv; Nonempty (LinearBraidedEquivalence ℂ C D) :=
  (table_of_nine h l).some.orbit (table_of_nine g m).some

end CatLib.SmallGlobal.Cubic
