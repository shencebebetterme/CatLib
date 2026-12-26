/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Surjective tensor functors between fusion categories and Frobenius–Perron dimensions.
-/
public import CatLib.TensorCategory.HomSymm
public import CatLib.TensorCategory.RankBound

@[expose] public section
open CatLib
/-!
# The image of the regular element under a surjective tensor functor

Let `F : C ⥤ D` be an additive monoidal functor between fusion categories over an algebraically
closed field `k` which is surjective: every simple object of `D` receives a non-zero morphism
from some `F X`.  Write `d_a` for the Frobenius–Perron dimension of a class `a` of simple
objects and `[F a : z]` for the multiplicity of the class `z` of `D` in `F a`.  Then (Etingof,
Gelaki, Nikshych and Ostrik, *Tensor categories*, Proposition 6.2.4) the image of the regular
element `∑ a, d_a a` of `C` is `FPdim C / FPdim D` times the regular element of `D`:

* `CatLib.TensorCategory.FPdimCat_mul_sum_FPdim_mul_finrank_of_surjective`:
  `FPdim D * ∑ a, d_a * [F a : z] = FPdim C * d_z` for every class `z` of `D`;
* `CatLib.TensorCategory.FPdimCat_eq_mul_finsum_of_surjective`: at the unit class,
  `FPdim C = FPdim D * ∑ a, d_a * dim Hom(F a, 𝟙)`.

The vector `v_z = ∑ a, d_a * [F a : z]` has positive coordinates, and `v * v = FPdim(C) v` for
the multiplication of the Grothendieck ring of `D`, because `F` is multiplicative on classes
(`CatLib.TensorCategory.sum_finrank_mul_fusionCoeff_map`) and the regular element of `C` is an eigenvector
of multiplication by every class (`CatLib.TensorCategory.FrobeniusPerron.sum_fusionCoeff_mul_FPdim`).  The
regular element of `D` is an eigenvector of left multiplication by `v` for the same eigenvalue.
The matrix of left multiplication by `v` has positive entries
(`CatLib.TensorCategory.exists_fusionCoeff_ne_zero`), so the two eigenvectors are proportional
(`CatLib.TensorCategory.exists_eq_mul_of_pos_of_eigen`), and the factor is found by taking dimensions.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u v' u'

namespace CatLib.TensorCategory

/-- An elementary Perron–Frobenius step: two eigenvectors of a matrix with positive entries for
the same eigenvalue, one with non-negative and one with positive coordinates, are
proportional. -/
theorem exists_eq_mul_of_pos_of_eigen {J : Type*} [Fintype J] [Nonempty J] (T : J → J → ℝ)
    (hT : ∀ i j, 0 < T i j) (l : ℝ) (v e : J → ℝ) (hv : ∀ j, 0 ≤ v j) (he : ∀ j, 0 < e j)
    (h1 : ∀ i, ∑ j, T i j * v j = l * v i) (h2 : ∀ i, ∑ j, T i j * e j = l * e i) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ j, v j = c * e j := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun j => v j / e j)
  refine ⟨v i₀ / e i₀, div_nonneg (hv i₀) (he i₀).le, ?_⟩
  have hx : ∀ j, 0 ≤ v j - v i₀ / e i₀ * e j := fun j => by
    have h := (le_div_iff₀ (he j)).1 (hi₀ j)
    linarith
  have h0 : v i₀ - v i₀ / e i₀ * e i₀ = 0 := by
    rw [div_mul_cancel₀ _ (he i₀).ne', sub_self]
  have hsum : ∑ j, T i₀ j * (v j - v i₀ / e i₀ * e j) = 0 := by
    have h3 : ∀ j, T i₀ j * (v j - v i₀ / e i₀ * e j) =
        T i₀ j * v j - v i₀ / e i₀ * (T i₀ j * e j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    rw [← mul_assoc, mul_comm (v i₀ / e i₀) l, mul_assoc, ← mul_sub, h0, mul_zero]
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hT i₀ j).le (hx j))).1 hsum
  intro j
  have h5 := (mul_eq_zero.1 (h4 j (Finset.mem_univ j))).resolve_left (hT i₀ j).ne'
  linarith

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]

/-- The regular element of a fusion category is an eigenvector of multiplication by every
class: `∑ b, N_{ab}^c * FPdim b = FPdim a * FPdim c`. -/
theorem FrobeniusPerron.sum_fusionCoeff_mul_FPdim [Fintype (SimpleClass C)]
    (a c : SimpleClass C) :
    ∑ b : SimpleClass C, (fusionMultiplicity k a.rep b.rep c.rep : ℝ) * FPdim b.rep =
      FPdim a.rep * FPdim c.rep := by
  have hsplit := AdmitsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
  rw [← FPdim_dual_out k a, FPdim_out_mul_out k (SimpleClass.dual k a) c]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [SimpleClass.fusionCoeff_frobenius_of_split k hsplit a b c]

omit [IsAlgClosed k] in
/-- For two classes `b`, `c` of simple objects of a fusion category some class `a` has
`c` in the product `a ⊗ b`: take `a` in `c ⊗ ᘁb`. -/
theorem exists_fusionCoeff_ne_zero (b c : SimpleClass C) :
    ∃ a : SimpleClass C, fusionMultiplicity k a.rep b.rep c.rep ≠ 0 := by
  let := AdmitsMultitensor.rigidCategory k C
  have hadd := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have hW : ¬ IsZero (c.rep ⊗ ᘁ(b.rep)) := fun h0 => by
    have h1 := FrobeniusPerron.FPdim_of_isZero h0
    rw [FrobeniusPerron.FPdim_tensor k] at h1
    have h2 := FrobeniusPerron.one_le_FPdim k c.rep (Simple.not_isZero _)
    have h3 : FPdim b.rep = FPdim (ᘁ(b.rep)) :=
      GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k (ᘁ(b.rep)) b.rep
    have h4 := FrobeniusPerron.one_le_FPdim k b.rep (Simple.not_isZero _)
    nlinarith
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨E⟩ := nonempty_decomposition_out k (c.rep ⊗ ᘁ(b.rep))
  have h5 : ∃ j, E.π j ≠ 0 := by
    by_contra hcon
    apply hW
    rw [IsZero.iff_id_eq_zero, ← E.total]
    exact Finset.sum_eq_zero fun j _ => by rw [not_exists_not.1 hcon j, zero_comp]
  obtain ⟨j, hj⟩ := h5
  refine ⟨E.idx j, ?_⟩
  have h6 : tensorRightHomEquiv c.rep (ᘁ(b.rep)) b.rep (E.idx j).rep (E.π j) ≠ 0 := fun h0 => by
    apply hj
    have h7 := congrArg (tensorRightHomEquiv c.rep (ᘁ(b.rep)) b.rep (E.idx j).rep).symm h0
    rw [Equiv.symm_apply_apply] at h7
    rw [h7]
    simp [tensorRightHomEquiv]
  have : Nontrivial (c.rep ⟶ (E.idx j).rep ⊗ b.rep) := ⟨⟨_, 0, h6⟩⟩
  exact Module.finrank_pos.ne'

end Fusion

section Functor

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [AdmitsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [AdmitsFusion k D] (F : C ⥤ D)

omit [IsAlgClosed k] in
/-- If every simple object of the target receives a non-zero morphism from the image of an
additive functor between fusion categories, every class of simple objects of the target
occurs in the image of a simple object. -/
theorem exists_finrank_out_map_out_ne_zero [F.Additive]
    (hF : ∀ Y : D, Simple Y → ∃ (X : C) (f : F.obj X ⟶ Y), f ≠ 0) (z : SimpleClass D) :
    ∃ a : SimpleClass C, finrank k (z.rep ⟶ F.obj a.rep) ≠ 0 := by
  have := AdmitsLocallyFinite.hasKernels k D
  have := fun X Y : D => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨X, f, hf⟩ := hF z.rep inferInstance
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨E⟩ := nonempty_decomposition_out k X
  have h1 : ∃ j, F.map (E.ι j) ≫ f ≠ 0 := by
    by_contra hcon
    apply hf
    have h2 : f = F.map (𝟙 X) ≫ f := by simp
    rw [h2, ← E.total, F.map_sum, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by
      rw [F.map_comp, Category.assoc, not_exists_not.1 hcon j, comp_zero]
  obtain ⟨j, hj⟩ := h1
  refine ⟨E.idx j, ?_⟩
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  rw [finrank_hom_comm_of_isSemisimple]
  have : Nontrivial (F.obj (E.idx j).rep ⟶ z.rep) := ⟨⟨_, 0, hj⟩⟩
  exact Module.finrank_pos.ne'

variable [F.Monoidal] [F.Additive]

/-- The multiplicities of the simple objects of the target in the images of the simple objects
under an additive monoidal functor `F` between fusion categories are compatible with the
fusion rules: both sides count the class `z'` in `F a ⊗ F b ≅ F (a ⊗ b)`. -/
theorem sum_finrank_mul_fusionCoeff_map [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    (a b : SimpleClass C) (z' : SimpleClass D) :
    ∑ y : SimpleClass D, ∑ z : SimpleClass D,
        finrank k (y.rep ⟶ F.obj a.rep) * finrank k (z.rep ⟶ F.obj b.rep) *
          fusionMultiplicity k y.rep z.rep z'.rep =
      ∑ c : SimpleClass C, fusionMultiplicity k a.rep b.rep c.rep *
        finrank k (z'.rep ⟶ F.obj c.rep) := by
  classical
  let := AdmitsLocallyFinite.toAbelian k D
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsLocallyFinite.hasKernels k D
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have := fun X Y : D => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian k F
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  obtain ⟨m, hm⟩ := GrothendieckRing.exists_addMonoidHom_finrank_hom k z'.rep
  have hdecD := fun Y : D => GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k)
    (fun a : SimpleClass D => a.rep) SimpleClass.homOrthogonal_out
    (fun Y hY => SimpleClass.exists_iso_rep Y hY) Y
  have hdecC := fun X : C => GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k)
    (fun a : SimpleClass C => a.rep) SimpleClass.homOrthogonal_out
    (fun Y hY => SimpleClass.exists_iso_rep Y hY) X
  have h1 : GrothendieckRing.of (F.obj a.rep ⊗ F.obj b.rep) =
      ∑ y : SimpleClass D, ∑ z : SimpleClass D,
        ((finrank k (y.rep ⟶ F.obj a.rep) : ℤ) * (finrank k (z.rep ⟶ F.obj b.rep) : ℤ)) •
          GrothendieckRing.of (y.rep ⊗ z.rep) := by
    rw [GrothendieckRing.of_tensor, hdecD (F.obj a.rep), hdecD (F.obj b.rep),
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [GrothendieckRing.of_tensor, smul_mul_smul_comm]
  have h2 : GrothendieckRing.of (F.obj a.rep ⊗ F.obj b.rep) =
      ∑ c : SimpleClass C, (fusionMultiplicity k a.rep b.rep c.rep : ℤ) •
        GrothendieckRing.of (F.obj c.rep) := by
    rw [GrothendieckRing.of_iso (Functor.Monoidal.μIso F a.rep b.rep),
      ← GrothendieckRing.map_of F, hdecC (a.rep ⊗ b.rep), map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, GrothendieckRing.map_of]
    rfl
  have h3 := congrArg m (h1.symm.trans h2)
  simp only [map_sum, map_zsmul, hm, smul_eq_mul] at h3
  unfold fusionMultiplicity
  exact_mod_cast h3

/-- **The image of the regular element under a surjective tensor functor** (Etingof, Gelaki,
Nikshych and Ostrik, *Tensor categories*, Proposition 6.2.4).  Let `F` be an additive monoidal
functor between fusion categories such that every simple object of the target receives a
non-zero morphism from the image of `F`.  For every class `z` of simple objects of the target,
`FPdim D * ∑ a, FPdim a * [F a : z] = FPdim C * FPdim z`, the sum over the classes `a` of
simple objects of the source, `[F a : z]` the multiplicity of `z` in `F a`. -/
theorem FPdimCat_mul_sum_FPdim_mul_finrank_of_surjective [Fintype (SimpleClass C)]
    (hF : ∀ Y : D, Simple Y → ∃ (X : C) (f : F.obj X ⟶ Y), f ≠ 0) (z : SimpleClass D) :
    fusionGlobalFPDim (C := D) k * ∑ a : SimpleClass C, FPdim a.rep * (finrank k (z.rep ⟶ F.obj a.rep) : ℝ) =
      fusionGlobalFPDim (C := C) k * FPdim z.rep := by
  classical
  let := AdmitsLocallyFinite.toAbelian k D
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsLocallyFinite.hasKernels k D
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨_, _⟩ := AdmitsLocallyFinite.exact_to_abelian k F
  have hfinD : Finite (SimpleClass D) := SimpleClass.finite_of_admits k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hnD : Nonempty (SimpleClass D) := ⟨SimpleClass.unit D k⟩
  let d : SimpleClass C → ℝ := fun a => FPdim a.rep
  let e : SimpleClass D → ℝ := fun y => FPdim y.rep
  let m : SimpleClass C → SimpleClass D → ℝ := fun a y =>
    (finrank k (y.rep ⟶ F.obj a.rep) : ℝ)
  let NC : SimpleClass C → SimpleClass C → SimpleClass C → ℝ := fun a b c =>
    (fusionMultiplicity k a.rep b.rep c.rep : ℝ)
  let ND : SimpleClass D → SimpleClass D → SimpleClass D → ℝ := fun x y z =>
    (fusionMultiplicity k x.rep y.rep z.rep : ℝ)
  let vv : SimpleClass D → ℝ := fun y => ∑ a, d a * m a y
  let l : ℝ := ∑ a, d a ^ 2
  let T : SimpleClass D → SimpleClass D → ℝ := fun z' z => ∑ y, vv y * ND y z z'
  have hd : ∀ a, 1 ≤ d a := fun a =>
    FrobeniusPerron.one_le_FPdim k a.rep (Simple.not_isZero _)
  have he : ∀ y, 1 ≤ e y := fun y =>
    FrobeniusPerron.one_le_FPdim k y.rep (Simple.not_isZero _)
  have hm0 : ∀ a y, 0 ≤ m a y := fun a y => Nat.cast_nonneg _
  have hN0 : ∀ x y z, 0 ≤ ND x y z := fun x y z => Nat.cast_nonneg _
  have hv0 : ∀ y, 0 ≤ vv y := fun y =>
    Finset.sum_nonneg fun a _ => mul_nonneg (le_trans zero_le_one (hd a)) (hm0 a y)
  have hdm : ∀ a, ∑ y, m a y * e y = d a := fun a => by
    rw [← FrobeniusPerron.FPdim_eq_sum_finrank_mul k (F.obj a.rep)]
    exact FrobeniusPerron.FPdim_map_obj k k F a.rep
  have hve : ∑ y, vv y * e y = l := by
    calc ∑ y, vv y * e y = ∑ a, d a * ∑ y, m a y * e y := by
          simp only [vv, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring
      _ = l := Finset.sum_congr rfl fun a _ => by rw [hdm a, pow_two]
  have hN2 : ∀ a b z', ∑ y, ∑ z, m a y * m b z * ND y z z' = ∑ c, NC a b c * m c z' :=
    fun a b z' => by
      simp only [m, ND, NC]
      exact_mod_cast sum_finrank_mul_fusionCoeff_map k F a b z'
  have hregC : ∀ a c, ∑ b, NC a b c * d b = d a * d c := fun a c =>
    FrobeniusPerron.sum_fusionCoeff_mul_FPdim k a c
  have hregD : ∀ y z', ∑ z, ND y z z' * e z = e y * e z' := fun y z' =>
    FrobeniusPerron.sum_fusionCoeff_mul_FPdim k y z'
  have hT2 : ∀ z', ∑ z, T z' z * e z = l * e z' := fun z' => by
    calc ∑ z, T z' z * e z = ∑ y, vv y * ∑ z, ND y z z' * e z := by
          simp only [T, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ y, vv y * e y * e z' := Finset.sum_congr rfl fun y _ => by rw [hregD]; ring
      _ = l * e z' := by rw [← Finset.sum_mul, hve]
  have hTm : ∀ z' b, ∑ z, T z' z * m b z = ∑ a, d a * ∑ c, NC a b c * m c z' := fun z' b => by
    calc ∑ z, T z' z * m b z = ∑ z, ∑ y, ∑ a, d a * (m a y * m b z * ND y z z') := by
          simp only [T, vv, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ z, ∑ a, ∑ y, d a * (m a y * m b z * ND y z z') :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ a, ∑ z, ∑ y, d a * (m a y * m b z * ND y z z') := Finset.sum_comm
      _ = ∑ a, ∑ y, ∑ z, d a * (m a y * m b z * ND y z z') :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a, d a * ∑ y, ∑ z, m a y * m b z * ND y z z' := by simp only [Finset.mul_sum]
      _ = ∑ a, d a * ∑ c, NC a b c * m c z' :=
          Finset.sum_congr rfl fun a _ => by rw [hN2]
  have hT1 : ∀ z', ∑ z, T z' z * vv z = l * vv z' := fun z' => by
    calc ∑ z, T z' z * vv z = ∑ z, ∑ b, d b * (T z' z * m b z) := by
          simp only [vv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b, ∑ z, d b * (T z' z * m b z) := Finset.sum_comm
      _ = ∑ b, d b * ∑ a, d a * ∑ c, NC a b c * m c z' :=
          Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum, hTm]
      _ = ∑ b, ∑ a, ∑ c, m c z' * (d a * (NC a b c * d b)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a, ∑ b, ∑ c, m c z' * (d a * (NC a b c * d b)) := Finset.sum_comm
      _ = ∑ a, ∑ c, ∑ b, m c z' * (d a * (NC a b c * d b)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, m c z' * (d a * (NC a b c * d b)) := Finset.sum_comm
      _ = ∑ c, m c z' * (l * d c) := Finset.sum_congr rfl fun c _ => by
          simp only [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by rw [hregC, pow_two, mul_assoc]
      _ = l * vv z' := by
          simp only [vv, Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
  have hvpos : ∀ y, 0 < vv y := fun y => by
    obtain ⟨a, ha⟩ := exists_finrank_out_map_out_ne_zero k F hF y
    have h1 : (1 : ℝ) ≤ m a y := by
      change (1 : ℝ) ≤ (finrank k (y.rep ⟶ F.obj a.rep) : ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
    exact Finset.sum_pos' (fun a _ => mul_nonneg (le_trans zero_le_one (hd a)) (hm0 a y))
      ⟨a, Finset.mem_univ a, mul_pos (lt_of_lt_of_le one_pos (hd a))
        (lt_of_lt_of_le one_pos h1)⟩
  have hTpos : ∀ z' z, 0 < T z' z := fun z' z => by
    obtain ⟨y, hy⟩ := exists_fusionCoeff_ne_zero k z z'
    have h1 : (1 : ℝ) ≤ ND y z z' := by
      change (1 : ℝ) ≤ (fusionMultiplicity k y.rep z.rep z'.rep : ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 hy
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hv0 y) (hN0 y z z'))
      ⟨y, Finset.mem_univ y, mul_pos (hvpos y) (lt_of_lt_of_le one_pos h1)⟩
  obtain ⟨c, -, hc⟩ := exists_eq_mul_of_pos_of_eigen T hTpos l vv e hv0
    (fun y => lt_of_lt_of_le one_pos (he y)) hT1 hT2
  have hC : fusionGlobalFPDim (C := C) k = l := by rw [fusionGlobalFPDim_eq_sum]
  have hD : fusionGlobalFPDim (C := D) k = ∑ y, e y ^ 2 := by rw [fusionGlobalFPDim_eq_sum]
  have hl : l = c * ∑ y, e y ^ 2 := by
    rw [← hve, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [hc y]; ring
  change fusionGlobalFPDim (C := D) k * vv z = fusionGlobalFPDim (C := C) k * e z
  rw [hC, hD, hc z, hl]
  ring

/-- **Surjective tensor functors and Frobenius–Perron dimensions.**  Let `F` be an additive
monoidal functor between fusion categories such that every simple object of the target
receives a non-zero morphism from the image of `F`.  Then
`FPdim C = FPdim D * ∑ a, FPdim a * dim Hom(F a, 𝟙)`, the sum over the classes `a` of simple
objects of the source. -/
theorem FPdimCat_eq_mul_finsum_of_surjective
    (hF : ∀ Y : D, Simple Y → ∃ (X : C) (f : F.obj X ⟶ Y), f ≠ 0) :
    fusionGlobalFPDim (C := C) k = fusionGlobalFPDim (C := D) k *
      ∑ᶠ a : SimpleClass C, FPdim a.rep * (finrank k (F.obj a.rep ⟶ 𝟙_ D) : ℝ) := by
  have := AdmitsLocallyFinite.hasKernels k D
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := FPdimCat_mul_sum_FPdim_mul_finrank_of_surjective k F hF (SimpleClass.unit D k)
  rw [FrobeniusPerron.FPdim_unit_out, mul_one] at h
  obtain ⟨i⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
  rw [← h, finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  rw [finrank_hom_comm_of_isSemisimple (F.obj a.rep) (𝟙_ D),
    (Linear.homCongr k i (Iso.refl (F.obj a.rep))).finrank_eq]

end Functor

end CatLib.TensorCategory
