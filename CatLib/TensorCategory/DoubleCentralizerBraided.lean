/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The double centralizer theorem for braided fusion categories, without a ribbon structure.
-/
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Generation
public import CatLib.TensorCategory.GlobalDim.Theorems
public import CatLib.TensorCategory.Pivotal.NormalizedOrthogonality
public import CatLib.FusionCategory.Dimension.SquaredNorm.Fusion
public import CatLib.TensorCategory.CentralizerModular
public import CatLib.TensorCategory.STilde

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The double centralizer theorem for braided fusion categories

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero.
No spherical or ribbon structure is assumed.

* `CatLib.TensorCategory.isNondegenerate_iff_hasTrivialMugerCenter`: the matrix `S̃` is non-degenerate if
  and only if the transparent objects are the sums of copies of the unit object;
* `CatLib.TensorCategory.centralizer_centralizer_of_hasTrivialMugerCenter`: in that case the centralizer
  of the centralizer of a fusion subcategory is the subcategory itself.

The dimensions that occur are products of the left and right dimensions of simple objects,
whose finite sums are not zero by the positivity of the squared norms.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace CatLib.TensorCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]

/-- The sum over a non-empty set of classes of simple objects of the products of the left and
right dimensions, taken with any two-sided duals, is not zero. -/
theorem sum_leftDim_mul_rightDim_ne_zero (X' : SimpleClass C → C)
    [∀ a : SimpleClass C, ExactPairing a.rep (X' a)]
    [∀ a : SimpleClass C, ExactPairing (X' a) a.rep] (dL dR : SimpleClass C → k)
    (hdL : ∀ a : SimpleClass C, Pivotal.leftTrace a.rep (X' a) (𝟙 a.rep) = dL a • 𝟙 (𝟙_ C))
    (hdR : ∀ a : SimpleClass C, Pivotal.rightTrace a.rep (X' a) (𝟙 a.rep) = dR a • 𝟙 (𝟙_ C))
    (S : Finset (SimpleClass C)) (hS : S.Nonempty) : ∑ a ∈ S, dL a * dR a ≠ 0 := by
  let r : RigidCategory C := AdmitsMultitensor.rigidCategory k C
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_bijective_algebraMap (AdmitsTensor.unit_scalars (k := k))
  let ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.rep).some
  have hval : ∀ a : SimpleClass C, dL a * dR a =
      endScalar k (quantumTraceToDoubleDual (ψ a).hom) * endScalar k (quantumTraceToDoubleDual ((ψ a).invᘁ)) := by
    intro a
    rw [endScalar_quantumTrace_mul_eq_trace_mul k (Iso.refl a.rep) (ψ a) (Y₂ := X' a), hdL,
      hdR, endScalar_smul_id k h1, endScalar_smul_id k h1, mul_comm]
  have : Nonempty S := hS.to_subtype
  rw [← Finset.sum_coe_sort]
  refine SquaredNorm.sum_ne_zero_of_nonneg_roots _ (fun a => ?_) fun a => ?_
  · rw [hval]
    exact endScalar_quantumTrace_mul_ne_zero k (ψ a)
  · rw [hval]
    exact exists_monic_aeval_endScalar_quantumTrace_mul k (ψ a)

variable [BraidedCategory C]

omit [IsAlgClosed k] [CharZero k] in
include k in
/-- The unit class is the only class of transparent simple objects when the Müger centre is
trivial. -/
theorem _root_.CatLib.SimpleClass.eq_of_forall_centralize_of_hasTrivialMugerCenter
    (h : HasTrivialMugerCenter C) {one a : SimpleClass C} (e1 : one.rep ≅ 𝟙_ C)
    (ha : ∀ b : SimpleClass C, Centralizes a.rep b.rep) : a = one := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have hM : mugerCenter C a.rep :=
    (centralizer_iff_forall_simpleClass k ⊤ a.rep).mpr fun b _ => ha b
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := h a.rep hM
  obtain ⟨j, hj⟩ : ∃ j, e.hom ≫ b.π j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply SimpleClass.id_out_ne_zero a
    have h0 : e.hom = 0 := hb.isLimit.hom_ext fun j => by
      cases j with
      | mk j => simpa using hno j
    rw [← e.hom_inv_id, h0, Limits.zero_comp]
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  by_contra hne
  apply hj
  rw [← Category.comp_id (e.hom ≫ b.π j), ← e1.inv_hom_id, ← Category.assoc,
    SimpleClass.homOrthogonal_out.eq_zero hne ((e.hom ≫ b.π j) ≫ e1.inv), Limits.zero_comp]

omit [CharZero k] in
open Classical in
/-- Nonvanishing of the intrinsic dimension is used only in the
direction from triviality of the Müger center to the normalized loop criterion. -/
theorem isNondegenerate_iff_hasTrivialMugerCenter_of_nonvanishing [RightRigidCategory C]
    (dim : HasTrivialMugerCenter C → globalDim k C ≠ 0) :
    IsNondegenerate k C ↔ HasTrivialMugerCenter C := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have hsplit := AdmitsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let r : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  let X' : SimpleClass C → C := fun a => (a.rep)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.rep := fun a =>
    Pivotal.twistedSwap a.rep (a.rep)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass C =>
    hsplit v.rep inferInstance (Pivotal.encircle i.rep (X' i) v.rep)
  choose dR hdR using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.rightTrace i.rep (X' i) (𝟙 i.rep))
  choose dL hdL using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.leftTrace i.rep (X' i) (𝟙 i.rep))
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k hsplit X'
  have hdual : ∀ i, Nonempty (X' i ≅ (dual i).rep) := fun i => ⟨(hdual' i).some.symm⟩
  obtain ⟨e1⟩ := SimpleClass.rep_iso (𝟙_ C)
  have hs : ∀ (a : SimpleClass C) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep :=
    fun a => hsplit a.rep inferInstance
  rw [isNondegenerate_iff_isUnit_det k X' m hm dR hdR]
  constructor
  · intro hdet
    have hK : IsUnit (Matrix.of fun v i : (Finset.univ : Finset (SimpleClass C)) =>
        m v i / dR i).det := by
      let e : (Finset.univ : Finset (SimpleClass C)) ≃ SimpleClass C :=
        Equiv.subtypeUnivEquiv Finset.mem_univ
      rw [show (Matrix.of fun v i : (Finset.univ : Finset (SimpleClass C)) => m v i / dR i) =
        (Matrix.of fun v i => m v i / dR i).submatrix e e from rfl, Matrix.det_submatrix_equiv_self]
      exact hdet
    have hZ := (Pivotal.exists_iso_tensor_of_isUnit_det_encircle (fun a : SimpleClass C => a.rep)
      X' SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero
      (fun Z => nonempty_decomposition_out k Z) _ e1 dual hdual Finset.univ (Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _)
      (fun y _ z _ => ⟨(nonempty_decomposition_out k _).some, fun _ => Finset.mem_univ _⟩)
      m hm dR hdR hK).1
    intro Y hY
    obtain ⟨D⟩ := nonempty_decomposition_out k Y
    have hidx : ∀ j, D.idx j = SimpleClass.of (𝟙_ C) := fun j => hZ _ (Finset.mem_univ _)
      fun u _ => (centralizer_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩ hY) u.rep trivial
    let e : ∀ j, (D.idx j).rep ≅ 𝟙_ C := fun j => eqToIso (by rw [hidx j]) ≪≫ e1
    let D' : Decomposition (fun _ : Unit => 𝟙_ C) Y :=
      { n := D.n
        idx := fun _ => ()
        ι := fun j => (e j).inv ≫ D.ι j
        π := fun j => D.π j ≫ (e j).hom
        ι_π := fun j => by
          rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π, Category.id_comp, Iso.inv_hom_id]
        ι_π_ne := fun j j' h => by
          rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π_ne j j' h, Limits.zero_comp,
            Limits.comp_zero]
        total := by simpa using D.total }
    obtain ⟨b, hpt, ⟨hb⟩⟩ := D'.exists_bicone
    exact ⟨_, b, ⟨hb⟩, ⟨eqToIso hpt.symm⟩⟩
  · intro h
    have hcen : ∀ w : SimpleClass C, (∀ u : SimpleClass C,
        CatLib.Centralizes w.rep u.rep) → w = SimpleClass.of (𝟙_ C) :=
      fun w hw => SimpleClass.eq_of_forall_centralize_of_hasTrivialMugerCenter k h e1 hw
    have hD : ∑ a, dL a * dR a ≠ 0 := by
      have hnz := dim h
      rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype] at hnz
      refine ne_of_eq_of_ne ?_ hnz
      exact Finset.sum_congr rfl fun a _ =>
        (squaredNorm_eq_mul_of_exactPairing k a.rep (X' a) (hdL a) (hdR a)).symm
    have hrow := Pivotal.sum_normalized_mul_dual_column (fun a : SimpleClass C => a.rep) X'
      SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero
      (fun Z => nonempty_decomposition_out k Z) _ e1 dual hdual m hm dL dR hdL hdR hcen hD
    let B : Matrix (SimpleClass C) (SimpleClass C) k := Matrix.of fun i w =>
      (∑ l, dL l * dR l)⁻¹ * (dL i * dR i * (dL w * dR w) * (m (dual w) i / dR i))
    have hBM : B * Matrix.of (fun v i => m v i / dR i) = 1 := by
      ext i j
      calc _ = (∑ l, dL l * dR l)⁻¹ * ∑ w, dL i * dR i * (dL w * dR w) * (m (dual w) i / dR i) *
            (m w j / dR j) := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun w _ => by simp only [B, Matrix.of_apply]; ring
        _ = _ := by
            rw [hrow i j, Matrix.one_apply, mul_ite, mul_zero, inv_mul_cancel₀ hD]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one_right _ hBM)

omit [CharZero k] in
theorem isNondegenerate_iff_hasTrivialMugerCenter_of_ne_zero [RightRigidCategory C]
    (hnz : globalDim k C ≠ 0) :
    IsNondegenerate k C ↔ HasTrivialMugerCenter C :=
  isNondegenerate_iff_hasTrivialMugerCenter_of_nonvanishing k (fun _ => hnz)

open Classical in
/-- In a braided fusion category over an algebraically closed field of characteristic zero, the
matrix `S̃` is non-degenerate exactly when the Müger centre is trivial. -/
theorem isNondegenerate_iff_hasTrivialMugerCenter :
    IsNondegenerate k C ↔ HasTrivialMugerCenter C := by
  let r : RigidCategory C := AdmitsMultitensor.rigidCategory k C
  exact isNondegenerate_iff_hasTrivialMugerCenter_of_ne_zero k (globalDim_ne_zero_proved k C)

open Classical in
include k in
/-- **The double centralizer theorem** (Drinfeld, Gelaki, Nikshych, Ostrik, Theorem 3.10): in a
braided fusion category with trivial Müger centre over an algebraically closed field of
characteristic zero, a fusion subcategory is the centralizer of its centralizer. -/
theorem centralizer_centralizer_of_hasTrivialMugerCenter (h : HasTrivialMugerCenter C)
    (P : ObjectProperty C) [IsThickMonoidal P]
    (hP : ∀ X X' : C, ExactPairing X X' → P X → P X') :
    braidedCentralizer (braidedCentralizer P) = P := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  refine le_antisymm (fun Y hY => ?_) (le_doubleCentralizer P)
  obtain ⟨DY⟩ := nonempty_decomposition_out k Y
  refine IsThickMonoidal.prop_of_decomposition P DY fun j => ?_
  have hz : braidedCentralizer (braidedCentralizer P) (DY.idx j).rep :=
    centralizer_of_retract ⟨DY.ι j, DY.π j, DY.ι_π j⟩ hY
  have hsplit := AdmitsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  obtain ⟨ab, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let r : RigidCategory C := AdmitsMultitensor.rigidCategory k C
  let X' : SimpleClass C → C := fun a => (a.rep)ᘁ
  let _ : ∀ a : SimpleClass C, ExactPairing (X' a) a.rep := fun a =>
    Pivotal.twistedSwap a.rep (a.rep)ᘁ (Iso.refl _)
  choose m hm using fun v i : SimpleClass C =>
    hsplit v.rep inferInstance (Pivotal.encircle i.rep (X' i) v.rep)
  choose dR hdR using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.rightTrace i.rep (X' i) (𝟙 i.rep))
  choose dL hdL using fun i : SimpleClass C =>
    hsplit (𝟙_ C) hsimple1 (Pivotal.leftTrace i.rep (X' i) (𝟙 i.rep))
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k hsplit X'
  have hdual : ∀ i, Nonempty (X' i ≅ (dual i).rep) := fun i => ⟨(hdual' i).some.symm⟩
  obtain ⟨e1⟩ := SimpleClass.rep_iso (𝟙_ C)
  let K : Finset (SimpleClass C) := Finset.univ.filter fun a => P a.rep
  have hK : ∀ a, a ∈ K ↔ P a.rep := fun a => by simp [K]
  refine (hK _).mp (Pivotal.mem_of_forall_monodromy_eq_id (fun a : SimpleClass C => a.rep) X'
    SimpleClass.homOrthogonal_out (fun a => hsplit a.rep inferInstance)
    SimpleClass.id_out_ne_zero (fun Z => nonempty_decomposition_out k Z) _ e1 dual hdual m hm dL
    dR hdL hdR
    (fun w hw => SimpleClass.eq_of_forall_centralize_of_hasTrivialMugerCenter k h e1 hw)
    (sum_leftDim_mul_rightDim_ne_zero k X' dL dR hdL hdR) K
    ((hK _).mpr (IsThickMonoidal.prop_of_iso P e1.symm P.prop_unit)) (fun i hi => (hK _).mpr
      (IsThickMonoidal.prop_of_iso P (hdual i).some (hP i.rep _ inferInstance ((hK i).mp hi))))
    (fun y hy z hz => ?_) _ fun v hv => (hz v.rep ?_).symm)
  · obtain ⟨D⟩ := nonempty_decomposition_out k (y.rep ⊗ z.rep)
    exact ⟨D, fun j => (hK _).mpr (P.prop_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩
      (P.prop_tensor ((hK y).mp hy) ((hK z).mp hz)))⟩
  · exact (centralizer_iff_forall_simpleClass k P v.rep).mpr fun a ha => hv a ((hK a).mpr ha)

end CatLib.TensorCategory
