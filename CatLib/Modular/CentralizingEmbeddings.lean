/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.SimpleClassFunctor
public import CatLib.TensorCategory.Embedding
public import CatLib.Modular.Transparency
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
open CatLib.TensorCategory (globalDim)
attribute [local instance] CatLib.AdmitsFusion.ofExisting
open CatLib
/-! # Two mutually centralizing embeddings bound the rank of a modular category -/

open CategoryTheory MonoidalCategory Module

namespace CatLib.FusionCategory

universe w v v' u u'

section Multiplicity

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

variable [BraidedCategory C]

/-- The sum of the squared multiplicities in a product of two simple objects is the sum over the
classes of the products of those in the two products with the duals. -/
theorem sum_multiplicity_sq_tensor [Fintype (SimpleClass C)] (U V : SimpleClass C) :
    ∑ z, LocallyFinite.multiplicity k (U.rep ⊗ V.rep) z ^ 2 =
      ∑ W, LocallyFinite.multiplicity k ((SimpleClass.dual k U).rep ⊗ U.rep) W *
        LocallyFinite.multiplicity k ((SimpleClass.dual k V).rep ⊗ V.rep) W := by
  have := IsMultifusionCategory.schur k (C := C)
  set U' := SimpleClass.dual k U
  calc ∑ z, LocallyFinite.multiplicity k (U.rep ⊗ V.rep) z ^ 2
      = ∑ z, LocallyFinite.multiplicity k (U.rep ⊗ V.rep) z *
          LocallyFinite.multiplicity k ((tensorLeft U'.rep).obj z.rep) V :=
        Finset.sum_congr rfl fun z _ => by
          rw [sq, show (tensorLeft U'.rep).obj z.rep = U'.rep ⊗ z.rep from rfl,
            multiplicity_dualClass_tensor U z V]
    _ = LocallyFinite.multiplicity k ((tensorLeft U'.rep).obj (U.rep ⊗ V.rep)) V :=
        ((IsMultifusionCategory.semisimple (k := k) _).multiplicity_map k (tensorLeft U'.rep) V).symm
    _ = LocallyFinite.multiplicity k ((tensorRight V.rep).obj (U'.rep ⊗ U.rep)) V :=
        congrFun (LocallyFinite.multiplicity_congr k (α_ U'.rep U.rep V.rep).symm) V
    _ = _ := by
        rw [(IsMultifusionCategory.semisimple (k := k) _).multiplicity_map k (tensorRight V.rep) V]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [show (tensorRight V.rep).obj W.rep = W.rep ⊗ V.rep from rfl,
          congrFun (LocallyFinite.multiplicity_congr k (β_ W.rep V.rep)) V,
          multiplicity_dualClass_tensor V V W]

end Multiplicity

section Positive

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonStructure C] [IsFusionCategory k C]
  [Finite (SimpleClass C)]

/-- The products of the entries of a row of the S-matrix with those of the dual row do not sum to
zero over a set of classes at one of which the row does not vanish. -/
theorem sum_sMatrix_mul_sMatrix_dualClass_ne_zero (X : SimpleClass C) {S : Finset (SimpleClass C)}
    {Z₀ : SimpleClass C} (hmem : Z₀ ∈ S) (h0 : sMatrix k C X Z₀ ≠ 0) :
    ∑ Z ∈ S, sMatrix k C X Z * sMatrix k C (SimpleClass.dual k X) Z ≠ 0 := by
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  obtain ⟨φ⟩ : Nonempty (algebraicClosure ℚ k →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  have hm : ∀ X Y : SimpleClass C, sMatrix k C X Y ∈ algebraicClosure ℚ k := fun X Y => by
    obtain ⟨p, hp, hp0⟩ := isIntegral_sMatrix (k := k) X Y
    exact mem_algebraicClosure_iff.2 (IsIntegral.tower_top (R := ℤ) ⟨p, hp, hp0⟩).isAlgebraic
  let s : SimpleClass C → SimpleClass C → algebraicClosure ℚ k :=
    fun X Y => ⟨sMatrix k C X Y, hm X Y⟩
  have key : ∀ Z, φ (s X Z * s (SimpleClass.dual k X) Z) =
      (Complex.normSq (φ (s X Z)) : ℂ) := fun Z => by
    have hc := map_sMatrix_conj (k := k) (algebraicClosure ℚ k).val.toRingHom φ.toRingHom s
      (fun _ _ => rfl) Z X
    rw [show s Z X = s X Z from Subtype.ext (sMatrix_comm Z X),
      show s Z (SimpleClass.dual k X) = s (SimpleClass.dual k X) Z from
        Subtype.ext (sMatrix_comm Z _)] at hc
    rw [map_mul, ← Complex.mul_conj]
    exact congrArg _ hc.symm
  intro h
  have h' : (∑ Z ∈ S, s X Z * s (SimpleClass.dual k X) Z) = 0 := by
    refine Subtype.ext ?_
    push_cast
    exact h
  have h'' := congrArg φ h'
  rw [map_sum, Finset.sum_congr rfl fun Z _ => key Z, map_zero, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun Z _ => Complex.normSq_nonneg _]
    at h''
  have h3 := h'' Z₀ hmem
  rw [Complex.normSq_eq_zero, map_eq_zero] at h3
  exact h0 (congrArg Subtype.val h3)

/-- The squared dimensions of a non-empty set of classes do not sum to zero. -/
theorem sum_qdim_sq_ne_zero {S : Finset (SimpleClass C)} (hS : S.Nonempty) :
    ∑ Z ∈ S, qdim k Z.rep ^ 2 ≠ 0 := by
  obtain ⟨Z₀, hZ₀⟩ := hS
  have h := sum_sMatrix_mul_sMatrix_dualClass_ne_zero (k := k) (SimpleClass.unit C k) hZ₀
    (by rw [sMatrix_unitClass_left]; exact qdim_simple_ne_zero _)
  have hd : SimpleClass.dual k (SimpleClass.unit C k) = SimpleClass.unit C k := by
    have h' := multiplicity_unitClass (k := k) (SimpleClass.unit C k) (SimpleClass.unit C k)
    rw [LocallyFinite.multiplicity_congr k (((nonempty_unitClass_iso (k := k)).some ⊗ᵢ
        (nonempty_unitClass_iso (k := k)).some) ≪≫ λ_ (𝟙_ C) ≪≫
          (nonempty_unitClass_iso (k := k)).some.symm), LocallyFinite.multiplicity_simple] at h'
    by_contra hne
    simp [hne] at h'
  simpa only [hd, sMatrix_unitClass_left, ← sq] using h

omit [CharZero k] [RibbonStructure C] in
/-- A function on the classes following the fusion rules is orthogonal to every other one which
is the same at dual classes. -/
theorem sum_mul_eq_zero_of_mul_eq_sum (χ g : SimpleClass C → k)
    (hχ : ∀ Z Y : SimpleClass C,
      χ Z * χ Y = ∑ W, (LocallyFinite.multiplicity k (Z.rep ⊗ Y.rep) W : k) * χ W)
    (hdual : ∀ Y, χ (SimpleClass.dual k Y) = χ Y)
    (hmul : ∀ Z Y : SimpleClass C,
      g Z * g Y = ∑ W, (LocallyFinite.multiplicity k (Z.rep ⊗ Y.rep) W : k) * g W)
    (h : ∃ Z, g Z ≠ χ Z) :
    ∑ Y, χ Y * g Y = 0 := by
  obtain ⟨Z, hZ⟩ := h
  set D := SimpleClass.dual k (C := C)
  have hD : Function.Involutive D := SimpleClass.dual_dual k
  have key : g Z * ∑ Y, χ Y * g Y = χ Z * ∑ Y, χ Y * g Y := by
    calc g Z * ∑ Y, χ Y * g Y
        = ∑ Y : SimpleClass C, ∑ W : SimpleClass C,
            χ Y * ((LocallyFinite.multiplicity k (Z.rep ⊗ Y.rep) W : k) * g W) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun Y _ => by rw [← Finset.mul_sum, ← hmul]; ring
      _ = ∑ W, g W * ∑ Y : SimpleClass C,
            (LocallyFinite.multiplicity k (Z.rep ⊗ (D W).rep) (D Y) : k) * χ (D Y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [multiplicity_rotate, hdual]
          ring
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ => ?_
          have e := Equiv.sum_comp hD.toPerm fun Y : SimpleClass C =>
            (LocallyFinite.multiplicity k (Z.rep ⊗ (D W).rep) Y : k) * χ Y
          simp only [Function.Involutive.coe_toPerm] at e
          rw [e, ← hχ, hdual]
          ring
  exact (mul_eq_mul_right_iff.1 key).resolve_left hZ

end Positive

section Embeddings

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonStructure C] [IsFusionCategory k C]
  [Finite (SimpleClass C)] {M : Type u'} [Category.{v'} M] [Abelian M] [Linear k M]
  [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M] [RigidCategory M]
  [BraidedCategory M] [RibbonStructure M] [IsFusionCategory k M] [Finite (SimpleClass M)]
  (F G : C ⥤ M) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
  [G.Monoidal] [G.Additive] [G.Linear k] [G.Full] [G.Faithful]

omit [RibbonStructure C] [BraidedCategory C] in
/-- The fusion rules of the source for the entries of a row at the images. -/
theorem sMatrix_mul_simpleImage (w : SimpleClass M) (Z Y : SimpleClass C) :
    sMatrix k M w (SimpleClass.mapOfFull k F Z) * sMatrix k M w (SimpleClass.mapOfFull k F Y) =
      qdim k w.rep * ∑ W, (LocallyFinite.multiplicity k (Z.rep ⊗ Y.rep) W : k) *
        sMatrix k M w (SimpleClass.mapOfFull k F W) := by
  rw [sMatrix_mul_eq_sum, ← sum_multiplicity_obj (k := k) F (Z.rep ⊗ Y.rep)
    fun t => sMatrix k M w t]
  congr 1
  refine Finset.sum_congr (by ext; simp) fun t _ => ?_
  rw [LocallyFinite.multiplicity_congr k (((SimpleClass.repMapOfFullIso k F Z) ⊗ᵢ
      (SimpleClass.repMapOfFullIso k F Y)) ≪≫
    Functor.Monoidal.μIso F Z.rep Y.rep)]

variable (hqF : ∀ X : C, qdim k (F.obj X) = qdim k X)

omit [G.Monoidal] [G.Additive] [G.Linear k] [G.Full] [G.Faithful] [Finite (SimpleClass C)]
  [Finite (SimpleClass M)] [F.Monoidal] in
include hqF in
/-- The dimension of the image of a class. -/
theorem qdim_simpleImage (Z : SimpleClass C) :
    qdim k (SimpleClass.mapOfFull k F Z).rep = qdim k Z.rep := by
  rw [qdim_congr (SimpleClass.repMapOfFullIso k F Z), hqF]

open scoped Classical in
/-- The dimensions of the source pair to its dimension with a row proportional to them on the
images, and to zero with any other row. -/
theorem sum_qdim_mul_sMatrix_simpleImage [CharZero k] (w : SimpleClass M) :
    ∑ Y, qdim k Y.rep * sMatrix k M w (SimpleClass.mapOfFull k F Y) =
      if ∀ Z, sMatrix k M w (SimpleClass.mapOfFull k F Z) = qdim k w.rep * qdim k Z.rep
        then qdim k w.rep * globalDim k C else 0 := by
  split_ifs with h
  · rw [globalDim_eq_sum_qdim_sq, Finset.mul_sum]
    exact Finset.sum_congr (by ext; simp) fun Y _ => by rw [h]; ring
  · have hw : qdim k w.rep ≠ 0 := qdim_simple_ne_zero w.rep
    push Not at h
    obtain ⟨Z, hZ⟩ := h
    have key := sum_mul_eq_zero_of_mul_eq_sum (k := k) (fun Y => qdim k Y.rep)
      (fun Y => sMatrix k M w (SimpleClass.mapOfFull k F Y) / qdim k w.rep) qdim_mul_eq_sum
      (fun Y => qdim_dualClass Y) (fun Z Y => ?_)
      ⟨Z, fun he => hZ (by rw [← he, mul_div_cancel₀ _ hw])⟩
    · calc ∑ Y, qdim k Y.rep * sMatrix k M w (SimpleClass.mapOfFull k F Y)
          = qdim k w.rep *
            ∑ Y, qdim k Y.rep * (sMatrix k M w (SimpleClass.mapOfFull k F Y) / qdim k w.rep) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun Y _ => by field_simp
        _ = 0 := by rw [← mul_zero (qdim k w.rep), ← key]
    · rw [div_mul_div_comm, sMatrix_mul_simpleImage F, mul_div_mul_left _ _ hw, Finset.sum_div]
      exact Finset.sum_congr (by ext; simp) fun W _ => by rw [mul_div_assoc]

variable [CharZero k] (hqG : ∀ X : C, qdim k (G.obj X) = qdim k X)
  (hS : IsUnit (sMatrix k M)) (hdim : globalDim k M = globalDim k C ^ 2)
  (hcen : ∀ X Y : C, Centralizes (F.obj X) (G.obj Y))
  (hFG : ∀ X Y : SimpleClass C, Nonempty (F.obj X.rep ≅ G.obj Y.rep) →
    X = Y ∧ mugerCenter C X.rep)

open scoped Classical in
/-- The classes of the source with the same image under the two functors. -/
noncomputable abbrev sharedClasses : Finset (SimpleClass C) :=
  Finset.univ.filter fun e => SimpleClass.mapOfFull k F e = SimpleClass.mapOfFull k G e

open scoped Classical in
/-- The classes of the target that occur in products of the two images. -/
noncomputable abbrev productClasses : Finset (SimpleClass M) :=
  Finset.univ.filter fun z => ∃ X Y : SimpleClass C,
    LocallyFinite.multiplicity k ((SimpleClass.mapOfFull k F X).rep ⊗ (SimpleClass.mapOfFull k G Y).rep) z ≠ 0

omit [BraidedCategory C] [RibbonStructure C] [RibbonStructure M] [F.Monoidal]
  [G.Monoidal] [CharZero k] in
include hcen in
/-- A shared class centralizes the constituents of the products of the two images. -/
theorem centralizes_of_shared {e : SimpleClass C} (he : e ∈ sharedClasses (k := k) F G)
    {z : SimpleClass M} (hz : z ∈ productClasses (k := k) F G) :
    Centralizes (SimpleClass.mapOfFull k F e).rep z.rep := by
  classical
  simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [productClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨X, Y, hXY⟩ := hz
  have hX : Centralizes (SimpleClass.mapOfFull k F e).rep (SimpleClass.mapOfFull k F X).rep := by
    rw [he]
    exact (((hcen X.rep e.rep).of_iso_right (SimpleClass.repMapOfFullIso k G e).symm)
      |>.symm).of_iso_right (SimpleClass.repMapOfFullIso k F X).symm
  have hY : Centralizes (SimpleClass.mapOfFull k F e).rep (SimpleClass.mapOfFull k G Y).rep :=
    ((hcen e.rep Y.rep).of_iso_left (SimpleClass.repMapOfFullIso k F e).symm)
      |>.of_iso_right (SimpleClass.repMapOfFullIso k G Y).symm
  have := IsMultifusionCategory.schur k (C := M)
  rw [IsMultifusionCategory.multiplicity_eq_finrank_hom] at hXY
  obtain ⟨i, hi⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hXY)
  have := mono_of_nonzero_from_simple hi
  obtain ⟨r, -⟩ := HasSimpleBiproducts.exists_retract_of_mono i
  exact ((hX.tensor_right hY).symm.of_retract r).symm

omit [BraidedCategory C] [RibbonStructure C] [F.Monoidal] [G.Monoidal]
  [CharZero k] in
include hcen in
/-- At a constituent of a product of the images the row of a shared class is that of the
dimensions. -/
theorem sMatrix_shared_eq {e : SimpleClass C} (he : e ∈ sharedClasses (k := k) F G)
    {z : SimpleClass M} (hz : z ∈ productClasses (k := k) F G) :
    sMatrix k M (SimpleClass.dual k z) (SimpleClass.mapOfFull k F e) =
      qdim k z.rep * qdim k (SimpleClass.mapOfFull k F e).rep := by
  obtain ⟨a⟩ := (SimpleClass.dual_eq_iff k z _).1 rfl
  have h := ((centralizes_of_shared F G hcen he hz).symm.dual_left (D := (z.repᘁ : M))).symm.of_iso_right a
  rw [sMatrix_comm, sMatrix, Matrix.of_apply, hopfLinkScalar_of_centralizes (k := k) h,
    qdim_dualClass, mul_comm]

omit [BraidedCategory C] [RibbonStructure C] [BraidedCategory M] [RibbonStructure M]
  [Finite (SimpleClass M)] [CharZero k] in
/-- Shared classes are closed under duality. -/
theorem dualClass_mem_sharedClasses {e : SimpleClass C} (he : e ∈ sharedClasses (k := k) F G) :
    SimpleClass.dual k e ∈ sharedClasses (k := k) F G := by
  classical
  simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rw [SimpleClass.mapOfFull_dual, SimpleClass.mapOfFull_dual, he]

/-- The weight of a class in the product of the two images of the regular object. -/
noncomputable abbrev productWeight (z : SimpleClass M) : k :=
  ∑ X, ∑ Y, qdim k X.rep * qdim k Y.rep *
    (LocallyFinite.multiplicity k ((SimpleClass.mapOfFull k F X).rep ⊗ (SimpleClass.mapOfFull k G Y).rep) z : k)

open scoped Classical in
/-- The classes on whose rows both images have their dimensions. -/
noncomputable abbrev centralClasses : Finset (SimpleClass M) :=
  Finset.univ.filter fun w =>
    (∀ Z, sMatrix k M w (SimpleClass.mapOfFull k F Z) = qdim k w.rep * qdim k Z.rep) ∧
      ∀ Z, sMatrix k M w (SimpleClass.mapOfFull k G Z) = qdim k w.rep * qdim k Z.rep

open scoped Classical in
/-- The pairing of the weights with a row. -/
theorem sum_productWeight_mul_sMatrix (w : SimpleClass M) :
    ∑ z, productWeight (k := k) F G z * sMatrix k M w z =
      if w ∈ centralClasses (k := k) F G then qdim k w.rep * globalDim k C ^ 2 else 0 := by
  have hw : qdim k w.rep ≠ 0 := qdim_simple_ne_zero w.rep
  refine mul_left_cancel₀ hw ?_
  calc qdim k w.rep * ∑ z, productWeight (k := k) F G z * sMatrix k M w z
      = ∑ X, ∑ Y, qdim k X.rep * qdim k Y.rep *
          (qdim k w.rep * ∑ z, (LocallyFinite.multiplicity k ((SimpleClass.mapOfFull k F X).rep ⊗
            (SimpleClass.mapOfFull k G Y).rep) z : k) * sMatrix k M w z) := by
        simp only [productWeight, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun z _ => by ring
    _ = (∑ X, qdim k X.rep * sMatrix k M w (SimpleClass.mapOfFull k F X)) *
          ∑ Y, qdim k Y.rep * sMatrix k M w (SimpleClass.mapOfFull k G Y) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
        rw [show qdim k w.rep * ∑ z, (LocallyFinite.multiplicity k ((SimpleClass.mapOfFull k F X).rep ⊗
            (SimpleClass.mapOfFull k G Y).rep) z : k) * sMatrix k M w z =
          sMatrix k M w (SimpleClass.mapOfFull k F X) * sMatrix k M w (SimpleClass.mapOfFull k G Y) from
          (sMatrix_mul_eq_sum w _ _).trans (by congr) |>.symm]
        ring
    _ = _ := by
        rw [sum_qdim_mul_sMatrix_simpleImage F, sum_qdim_mul_sMatrix_simpleImage G]
        simp only [centralClasses, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hF : ∀ Z, sMatrix k M w (SimpleClass.mapOfFull k F Z) = qdim k w.rep * qdim k Z.rep
        · by_cases hG : ∀ Z, sMatrix k M w (SimpleClass.mapOfFull k G Z) = qdim k w.rep * qdim k Z.rep
          · rw [if_pos hF, if_pos hG, if_pos ⟨hF, hG⟩]; ring
          · simp [hG]
        · simp [hF]

open scoped Classical in
include hS hdim in
/-- The weight at a dual class, by inverting the S-matrix. -/
theorem productWeight_dualClass (x : SimpleClass M) :
    productWeight (k := k) F G (SimpleClass.dual k x) =
      ∑ w ∈ centralClasses (k := k) F G, qdim k w.rep * sMatrix k M x w := by
  have hD : globalDim k C ≠ 0 := globalDim_ne_zero_of_charZero k
  refine mul_left_cancel₀ (pow_ne_zero 2 hD) ?_
  calc globalDim k C ^ 2 * productWeight (k := k) F G (SimpleClass.dual k x)
      = ∑ z, productWeight (k := k) F G z *
          if SimpleClass.dual k x = z then globalDim k M else 0 := by
        rw [Finset.sum_congr rfl fun z _ => mul_ite _ _ _ _, hdim]
        simp [mul_comm]
    _ = ∑ w, sMatrix k M x w * ∑ z, productWeight (k := k) F G z * sMatrix k M w z := by
        simp only [← sphericalDim_eq_globalDim (C := M) (k := k),
          ← sum_sMatrix_mul_sMatrix hS, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr (by ext; simp) fun w _ =>
          Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by
        simp only [sum_productWeight_mul_sMatrix F G, mul_ite, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring

omit [F.Monoidal] [G.Monoidal] [CharZero k] in
include hqF hqG hcen in
/-- The image of a shared class is central. -/
theorem simpleImage_mem_centralClasses {e : SimpleClass C}
    (he : e ∈ sharedClasses (k := k) F G) :
    SimpleClass.mapOfFull k F e ∈ centralClasses (k := k) F G := by
  classical
  simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [centralClasses, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun Z => ?_, fun Z => ?_⟩
  · have h := ((hcen Z.rep e.rep).of_iso_left (SimpleClass.repMapOfFullIso k F Z).symm)
      |>.of_iso_right (SimpleClass.repMapOfFullIso k G e).symm
    rw [he, sMatrix, Matrix.of_apply, hopfLinkScalar_of_centralizes (k := k) h.symm,
      qdim_simpleImage F hqF]
  · have h := ((hcen e.rep Z.rep).of_iso_left (SimpleClass.repMapOfFullIso k F e).symm)
      |>.of_iso_right (SimpleClass.repMapOfFullIso k G Z).symm
    rw [sMatrix, Matrix.of_apply, hopfLinkScalar_of_centralizes (k := k) h, qdim_simpleImage G hqG]

include hqF hqG hS hdim hcen hFG in
/-- Only images of shared classes are central. -/
theorem centralClasses_eq [DecidableEq (SimpleClass M)] :
    centralClasses (k := k) F G = (sharedClasses (k := k) F G).image (SimpleClass.mapOfFull k F) := by
  classical
  have hsub : (sharedClasses (k := k) F G).image (SimpleClass.mapOfFull k F) ⊆
      centralClasses (k := k) F G :=
    Finset.image_subset_iff.2 fun e he => simpleImage_mem_centralClasses F G hqF hqG hcen he
  have hunit : SimpleClass.dual k (SimpleClass.unit M k) = SimpleClass.unit M k := by
    rw [← SimpleClass.mapOfFull_unit k F, ← SimpleClass.mapOfFull_dual]
    congr 1
    by_contra hne
    have h := multiplicity_unitClass (k := k) (SimpleClass.unit C k) (SimpleClass.unit C k)
    rw [LocallyFinite.multiplicity_congr k (((nonempty_unitClass_iso (k := k)).some ⊗ᵢ
        (nonempty_unitClass_iso (k := k)).some) ≪≫ λ_ (𝟙_ C) ≪≫
          (nonempty_unitClass_iso (k := k)).some.symm), LocallyFinite.multiplicity_simple] at h
    simp [hne] at h
  have hweight : productWeight (k := k) F G (SimpleClass.unit M k) =
      ∑ e ∈ sharedClasses (k := k) F G, qdim k e.rep ^ 2 := by
    simp only [productWeight, multiplicity_unitClass, ← SimpleClass.mapOfFull_dual]
    have hiff : ∀ X Y, SimpleClass.mapOfFull k F (SimpleClass.dual k X) = SimpleClass.mapOfFull k G Y ↔
        Y = SimpleClass.dual k X ∧
          SimpleClass.dual k X ∈ sharedClasses (k := k) F G := fun X Y => by
      refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by
        simp only [sharedClasses, Finset.mem_filter] at h'; rw [h, h'.2]⟩
      obtain ⟨hXY, -⟩ := hFG _ Y ⟨(SimpleClass.repMapOfFullIso k F _).symm ≪≫
        eqToIso (congrArg SimpleClass.rep h) ≪≫ (SimpleClass.repMapOfFullIso k G Y)⟩
      refine ⟨hXY.symm, ?_⟩
      simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and]
      conv_rhs => rw [hXY]
      exact h
    simp only [hiff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
      ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hD : Function.Involutive (SimpleClass.dual k (C := C)) :=
      SimpleClass.dual_dual k
    rw [← Equiv.sum_comp hD.toPerm]
    simp only [Function.Involutive.coe_toPerm, hD _, qdim_dualClass, ← sq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcentral := productWeight_dualClass F G hS hdim (SimpleClass.unit M k)
  rw [hunit, hweight] at hcentral
  simp only [sMatrix_unitClass_left, ← sq] at hcentral
  by_contra hne
  refine sum_qdim_sq_ne_zero (k := k)
    (Finset.sdiff_nonempty.2 fun h => hne (Finset.Subset.antisymm h hsub)) ?_
  rw [Finset.sum_sdiff_eq_sub hsub, ← hcentral,
    Finset.sum_image fun _ _ _ _ h => SimpleClass.mapOfFull_injective k F h, sub_eq_zero]
  exact Finset.sum_congr rfl fun e _ => by rw [qdim_simpleImage F hqF]

include hqF hqG hS hdim hcen hFG in
/-- The weight of a constituent of a product of the images is proportional to its dimension. -/
theorem productWeight_eq {z : SimpleClass M} (hz : z ∈ productClasses (k := k) F G) :
    productWeight (k := k) F G z =
      (∑ e ∈ sharedClasses (k := k) F G, qdim k e.rep ^ 2) * qdim k z.rep := by
  classical
  have h := productWeight_dualClass F G hS hdim (SimpleClass.dual k z)
  rw [SimpleClass.dual_dual, centralClasses_eq F G hqF hqG hS hdim hcen hFG,
    Finset.sum_image fun _ _ _ _ h => SimpleClass.mapOfFull_injective k F h] at h
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sMatrix_shared_eq F G hcen he hz, qdim_simpleImage F hqF]
  ring

include hqF hqG hS hdim hcen hFG in
/-- The pairing of two rows over the constituents of the products of the images. -/
theorem sum_productClasses_sMatrix_mul [DecidableEq (SimpleClass M)] (x y : SimpleClass M) :
    (∑ e ∈ sharedClasses (k := k) F G, qdim k e.rep ^ 2) *
        ∑ z ∈ productClasses (k := k) F G, sMatrix k M x z * sMatrix k M y z =
      globalDim k C ^ 2 * ∑ e ∈ sharedClasses (k := k) F G,
        (LocallyFinite.multiplicity k (x.rep ⊗ y.rep) (SimpleClass.mapOfFull k F e) : k) * qdim k e.rep := by
  classical
  have hzero : ∀ z, z ∉ productClasses (k := k) F G → productWeight (k := k) F G z = 0 := by
    intro z hz
    simp only [productClasses, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_not] at hz
    simp [productWeight, hz]
  calc (∑ e ∈ sharedClasses (k := k) F G, qdim k e.rep ^ 2) *
        ∑ z ∈ productClasses (k := k) F G, sMatrix k M x z * sMatrix k M y z
      = ∑ z, productWeight (k := k) F G z *
          ∑ W, (LocallyFinite.multiplicity k (x.rep ⊗ y.rep) W : k) * sMatrix k M W z := by
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (productClasses (k := k) F G))
          fun z _ hz => by rw [hzero z hz, zero_mul]]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [productWeight_eq F G hqF hqG hS hdim hcen hFG hz, sMatrix_comm x, sMatrix_comm y,
          sMatrix_mul_eq_sum, mul_assoc]
        congr 2
        exact Finset.sum_congr (by ext; simp) fun W _ => by rw [sMatrix_comm z]
    _ = ∑ W, (LocallyFinite.multiplicity k (x.rep ⊗ y.rep) W : k) *
          ∑ z, productWeight (k := k) F G z * sMatrix k M W z := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by
        simp only [sum_productWeight_mul_sMatrix F G, mul_ite, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum,
          centralClasses_eq F G hqF hqG hS hdim hcen hFG]
        rw [Finset.sum_image fun _ _ _ _ h => SimpleClass.mapOfFull_injective k F h]
        exact Finset.sum_congr rfl fun e _ => by rw [qdim_simpleImage F hqF]; ring

end Embeddings

end CatLib.FusionCategory
