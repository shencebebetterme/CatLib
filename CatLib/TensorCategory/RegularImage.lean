/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:41:51 +08:00
-/
module

public import CatLib.TensorCategory.RegularProjective
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-! # Images of the regular virtual projective (EGNO 6.1.16 and 6.2.1)

For a quasi-tensor functor define the weight of `Y` by summing the dimensions of
`Hom(F(Pᵢ), Y)` with coefficients `FPdim(Xᵢ)`. This definition does not assume
that the images are projective. The regular action computes the weight after
tensoring with a dual image. Dominance then propagates a maximum of the ratio
of weight to dimension from a single simple to all objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiTensorStructure

open CategoryTheory Limits MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] RightRigidCategory.rightDual

section LocallyFiniteTarget
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D]
    [fc : Fintype (SimpleClass C)]
    {F : C ⥤ D} [F.Additive] (q : QuasiTensorStructure k F)
    (P : SimpleProjectiveCovers C)

local notation "I" => SimpleClass C
local notation "dC" => dimensionCharacter (C := C) k
local notation "hs" => split_of_isAlgClosed C k

/-- Evaluate the regular image on an object, before knowing whether the
functor preserves projectivity. On simples these are the desired coordinates. -/
def regularWeight (F : C ⥤ D) (Y : D) : ℝ :=
  ∑ i : I, dC (of i.rep) * (Module.finrank k (F.obj (P.obj i) ⟶ Y) : ℝ)

local notation "W" => regularWeight k P F

/-- Pull the dimension of maps to `Y` back to an integral linear functional
on the projective group. -/
private def homFunctional (F : C ⥤ D) (Y : D) : ProjectiveGrothendieckGroup C →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun j : IndecomposableProjectiveClass C =>
    (Module.finrank k (F.obj j.rep ⟶ Y) : ℤ)

omit fc [IsAlgClosed k] in
include k in
/-- Additivity preserves the finite direct sum even when the finite
indexing set lives in a higher universe. -/
theorem preserves_family (F : C ⥤ D) [F.Additive] {ι : Type*} [Fintype ι] (V : ι → C) :
    PreservesBiproduct V F := by
  refine ⟨fun hb => ⟨isBilimitOfTotal _ ?_⟩⟩
  simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
  erw [← F.map_sum, ← F.map_id, IsBilimit.total hb]

private theorem homFunctional_class (Y : D) (Q : C) [Projective Q] :
    homFunctional k F Y (P.projectiveClass k Q) =
      (Module.finrank k (F.obj Q ⟶ Y) : ℤ) := by
  let μ (i : I) := Module.finrank k (Q ⟶ i.rep)
  let V := fun a : (i : I) × Fin (μ i) => P.obj a.1
  have : PreservesBiproduct V F := preserves_family k F V
  let e := F.mapIso (P.decomposition k hs Q) ≪≫ F.mapBiproduct V
  rw [((Linear.homCongr k e (Iso.refl Y)).trans
    (biproductHomLinearEquiv k (F.obj ∘ V) Y)).finrank_eq,
    Module.finrank_pi_fintype, Fintype.sum_sigma]
  simp only [SimpleProjectiveCovers.projectiveClass, map_sum, map_nsmul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (Linear.homCongr k (F.mapIso (P.coverClassRepIso k i)) (Iso.refl Y)).finrank_eq
  simp [homFunctional, V, μ, h]
  change _ = ∑ _ : Fin (μ i), (Module.finrank k (F.obj (P.obj i) ⟶ Y) : ℤ)
  simp [μ]

private theorem pairing_homFunctional (Y : D) :
    P.regularPairing k (homFunctional k F Y) = W Y := by
  simp only [SimpleProjectiveCovers.regularPairing, homFunctional_class, Int.cast_natCast,
    regularWeight, mul_comm]

include q in
/-- A dual image can be moved across Hom. The projective regular action
then computes the new weight without an adjoint functor or a choice of
compatibility between the functor and duality. -/
theorem regularWeight_tensor (Y : D) (X : C) :
    W (Y ⊗ (F.obj X)ᘁ) = dC (of X) * W Y := by
  have h := (P.regularPairing_action k (of X) (homFunctional k F Y)).2
  rw [pairing_homFunctional, P.rightRepresentation_of k hs, MulOpposite.unop_op] at h
  rw [← h]
  have (i : I) := projective_tensor_right (P.obj i) X
  unfold SimpleProjectiveCovers.regularPairing regularWeight
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, P.rightTensor_class k hs, homFunctional_class, Int.cast_natCast]
  let e := (Linear.homCongr k (q.tensorIso.app (P.obj i, X)).symm (Iso.refl Y)).trans
    (tensorRightHomLinearEquiv k (F.obj (P.obj i)) (F.obj X) ((F.obj X)ᘁ) Y)
  erw [e.finrank_eq, mul_comm]

omit fc [IsAlgClosed k] in
/-- The failure of Hom dimensions to add is precisely the codimension
of the image of postcomposition with the quotient map. -/
private theorem hom_rank (T : D) (S : ShortComplex D) (h : S.ShortExact) :
    Module.finrank k (T ⟶ S.X₂) = Module.finrank k (T ⟶ S.X₁) +
      Module.finrank k (Linear.rightComp k T S.g).range := by
  have := h.mono_f
  let i := Linear.rightComp k T S.f
  let p := Linear.rightComp k T S.g
  have hi : Function.Injective i := fun _ _ e => (cancel_mono S.f).1 e
  have eq : p.ker = i.range := by
    ext f
    constructor
    · exact fun hf => h.exact.lift' f hf
    · rintro ⟨g, rfl⟩
      simp [p, i, LinearMap.mem_ker, Category.assoc]
  have dim := p.finrank_range_add_finrank_ker
  rw [eq, LinearMap.finrank_range_of_inj hi] at dim
  exact dim.symm.trans (Nat.add_comm _ _)

omit fc [IsAlgClosed k] in
private theorem hom_le (T : D) (S : ShortComplex D) (h : S.ShortExact) :
    Module.finrank k (T ⟶ S.X₂) ≤ Module.finrank k (T ⟶ S.X₁) + Module.finrank k (T ⟶ S.X₃) := by
  rw [hom_rank k T S h]
  exact Nat.add_le_add_left (Submodule.finrank_le _) _

omit [IsAlgClosed k] in
private theorem simple_dim_pos (i : I) : 0 < dC (of i.rep) :=
  fpDim_of_pos k _ (Simple.not_isZero _)

omit [F.Additive] [IsAlgClosed k] in
/-- The image weight is subadditive, even when the target has infinite rank. -/
theorem regularWeight_le (S : ShortComplex D) (h : S.ShortExact) :
    W S.X₂ ≤ W S.X₁ + W S.X₃ := by
  unfold regularWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hom_le k (F.obj (P.obj i)) S h)
    (simple_dim_pos k i).le

omit [F.Additive] [IsAlgClosed k] in
/-- The regular image weight depends only on the isomorphism class. -/
theorem weight_iso {U V : D} (e : U ≅ V) : W U = W V := by
  simp only [regularWeight, (Linear.homCongr k (Iso.refl _) e).finrank_eq]

end LocallyFiniteTarget

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [fc : Fintype (SimpleClass C)] [fd : Fintype (SimpleClass D)]
    {F : C ⥤ D} [F.Additive] (q : QuasiTensorStructure k F)
    (P : SimpleProjectiveCovers C)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass D
local notation "dC" => dimensionCharacter (C := C) k
local notation "dD" => dimensionCharacter (C := D) k
local notation "hs" => split_of_isAlgClosed C k
local notation "W" => regularWeight k P F

omit [F.Additive] [IsAlgClosed k] in
private theorem weight_bound (c : ℝ) (b : ∀ j : J, W j.rep ≤ c * dD (of j.rep))
    (Y : D) : W Y ≤ c * dD (of Y) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) Y
  induction s with
  | @zero Z hz =>
    have (i : I) := (hz.unique_from (F.obj (P.obj i))).some
    have eq : of Z = 0 := by
      rw [← ofCoordinates_class k Z, objectGrothendieckClass_zero k hz, map_zero]
    simp [regularWeight, Module.finrank_zero_of_subsingleton, eq]
  | snoc S h simple _ ih =>
    rw [of_shortExact S h, map_add, mul_add]
    refine (regularWeight_le k P S h).trans (add_le_add ih ?_)
    let e := SimpleClass.repOfIso S.X₃
    rw [← weight_iso k P e, ← of_iso e]
    exact b _

omit [F.Additive] [IsAlgClosed k] in
/-- Equality in the weight bound passes to both ends of a short exact
sequence, by subadditivity of the weight and additivity of dimension. -/
private theorem weight_ends (c : ℝ) (b : ∀ Y : D, W Y ≤ c * dD (of Y))
    (S : ShortComplex D) (h : S.ShortExact) (hm : W S.X₂ = c * dD (of S.X₂)) :
    W S.X₁ = c * dD (of S.X₁) ∧ W S.X₃ = c * dD (of S.X₃) := by
  have u := regularWeight_le (F := F) k P S h
  rw [hm, of_shortExact S h, map_add, mul_add] at u
  constructor <;> linarith [b S.X₁, b S.X₃]

include q in
/-- Dominance makes the weight proportional to dimension on *all* objects.
The maximum on simple objects controls every composition series, and the
tensor formula propagates equality to subquotients of all dual images. -/
theorem exists_regularWeight_scalar (dom : IsDominant F) :
    ∃ c : ℝ, ∀ Y : D, W Y = c * dD (of Y) := by
  have := RingCategory.simpleUnit (C := D) k
  let : Nonempty J := ⟨SimpleClass.of (𝟙_ D)⟩
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i : J => W i.rep / dD (of i.rep))
    Finset.univ_nonempty
  let Y := j.rep
  let c := W Y / dD (of Y)
  have pos (i : J) : 0 < dD (of i.rep) := simple_dim_pos k i
  have b := weight_bound (F := F) k P c fun i => (div_le_iff₀ (pos i)).mp
    (hj i (Finset.mem_univ _))
  have ends := weight_ends (F := F) k P c b
  have atY : W Y = c * dD (of Y) := (div_mul_cancel₀ _ (pos j).ne').symm
  have atImage (X : C) : W (Y ⊗ (F.obj X)ᘁ) = c * dD (of (Y ⊗ (F.obj X)ᘁ)) := by
    have eq : dD (of ((F.obj X)ᘁ : D)) = dC (of X) :=
      (GrothendieckRing.fpDim_dual k (F.obj X)).trans (q.fpDim_map k X)
    rw [q.regularWeight_tensor k P, atY, of_tensor, map_mul, eq]
    ring
  have atTensor (Z : D) : W (Y ⊗ Z) = c * dD (of (Y ⊗ Z)) := by
    obtain ⟨X, T, i, p, hi, hp⟩ := dom (ᘁZ : D)
    have si := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact i) hi
      (inferInstanceAs (Epi (cokernel.π i)))
    have sp := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
      (inferInstanceAs (Mono (kernel.ι p))) hp
    have mid := (ends _ (tensorLeft_shortExact Y (rightDual_shortExact k _ si)) (atImage X)).2
    have last := (ends _ (tensorLeft_shortExact Y (rightDual_shortExact k _ sp)) mid).1
    let e : ((ᘁZ)ᘁ : D) ≅ Z := rightDualIso (RightRigidCategory.rightDual (ᘁZ : D)).exact
      (LeftRigidCategory.leftDual Z).exact
    rw [← weight_iso k P (Iso.refl Y ⊗ᵢ e), ← of_iso (Iso.refl Y ⊗ᵢ e)]
    exact last
  refine ⟨c, fun Z => ?_⟩
  have ep : Epi (ε_ (ᘁY : D) Y) := by
    apply epi_of_nonzero_to_simple
    intro h
    have e := ExactPairing.coevaluation_evaluation (ᘁY : D) Y
    simp [h] at e
    exact id_nonzero Y (by
      simpa using congrArg (fun f => (ρ_ Y).inv ≫ f ≫ (λ_ Y).hom) e.symm)
  let ev := ε_ (ᘁY : D) Y
  have ex := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact ev)
    (inferInstanceAs (Mono (kernel.ι ev))) ep
  let e := α_ Y (ᘁY : D) Z
  have mid := atTensor ((ᘁY : D) ⊗ Z)
  rw [← weight_iso k P e, ← of_iso e] at mid
  rw [← weight_iso k P (λ_ Z), ← of_iso (λ_ Z)]
  exact (ends _ (tensorRight_shortExact Z ex) mid).2

omit fd [F.Additive] [IsAlgClosed k] in
/-- Because all the simple dimensions are positive, equality for their
weighted sum forces equality in every individual Hom-dimension bound. -/
private theorem hom_eq_of_weight_eq (S : ShortComplex D) (h : S.ShortExact)
    (eq : W S.X₂ = W S.X₁ + W S.X₃) (i : I) :
    Module.finrank k (F.obj (P.obj i) ⟶ S.X₂) = Module.finrank k (F.obj (P.obj i) ⟶ S.X₁) +
      Module.finrank k (F.obj (P.obj i) ⟶ S.X₃) := by
  unfold regularWeight at eq
  rw [← Finset.sum_add_distrib] at eq
  have bound (j : I) (_ : j ∈ Finset.univ) :
      dC (of j.rep) * (Module.finrank k (F.obj (P.obj j) ⟶ S.X₂) : ℝ) ≤
        dC (of j.rep) * (Module.finrank k (F.obj (P.obj j) ⟶ S.X₁) : ℝ) +
        dC (of j.rep) * (Module.finrank k (F.obj (P.obj j) ⟶ S.X₃) : ℝ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hom_le k (F.obj (P.obj j)) S h)
      (simple_dim_pos k j).le
  have he := (Finset.sum_eq_sum_iff_of_le bound).mp eq i (Finset.mem_univ _)
  rw [← mul_add] at he
  exact_mod_cast mul_left_cancel₀ (simple_dim_pos k i).ne' he

include q in
/-- Equality of the weights on all short exact sequences gives the lifting
property for each image of an indecomposable projective cover. -/
theorem projective_image_cover (dom : IsDominant F) (i : I) :
    Projective (F.obj (P.obj i)) := by
  obtain ⟨c, hc⟩ := q.exists_regularWeight_scalar k P dom
  constructor
  intro U V f p hp
  let S := ShortComplex.kernelSequence p
  have h : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
    (inferInstanceAs (Mono (kernel.ι p))) hp
  have eq : W S.X₂ = W S.X₁ + W S.X₃ := by
    rw [hc, hc, hc, of_shortExact S h, map_add, mul_add]
  have he := hom_eq_of_weight_eq k P S h eq i
  rw [hom_rank k _ S h] at he
  have surj : Function.Surjective (Linear.rightComp k (F.obj (P.obj i)) S.g) :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (Nat.add_left_cancel he))
  exact surj f

omit fc fd in
include q in
/-- EGNO 6.1.16. A dominant quasi-tensor functor between finite tensor
categories preserves projectives. Coherence of the tensor comparisons
is not required. -/
theorem preservesProjectives_of_dominant (dom : IsDominant F) :
    F.PreservesProjectiveObjects where
  projective_obj {Q} hQ := by
    let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    let A := SimpleProjectiveCovers.choose k C
    let μ (i : I) := Module.finrank k (Q ⟶ i.rep)
    let V := fun a : (i : I) × Fin (μ i) => A.obj a.1
    have : PreservesBiproduct V F := preserves_family k F V
    let e := F.mapIso (A.decomposition k hs Q) ≪≫ F.mapBiproduct V
    have (a : (i : I) × Fin (μ i)) : Projective ((F.obj ∘ V) a) :=
      q.projective_image_cover k A dom a.1
    exact Projective.of_iso e.symm (projective_biproduct (F.obj ∘ V))

omit fc in
/-- For a projective object, the dimensions of maps to simples count
the indecomposable summands. Applying the dimension character to the
Cartan map gives the weighted sum of their dimensions. -/
theorem projective_dimension (Q : SimpleProjectiveCovers D) (T : D) [Projective T] :
    (∑ j : J, (Module.finrank k (T ⟶ j.rep) : ℝ) * dD (of (Q.obj j))) = dD (of T) := by
  have cover (j : J) :
      SimpleProjectiveCovers.cartanMap k (Finsupp.single (Q.coverClass k j) (1 : ℤ)) =
        of (Q.obj j) := by
    rw [← Q.projectiveClass_cover k (split_of_isAlgClosed D k), Q.cartanMap_cover k]
  have eq := congrArg (dimensionCharacter (C := D) k) (Q.cartanMap_projectiveClass k T)
  simpa only [SimpleProjectiveCovers.projectiveClass, map_sum, map_nsmul, cover,
    nsmul_eq_mul, map_mul, map_natCast] using eq

omit fd in
/-- Compute global dimension using arbitrary choices of projective covers
and of the enumeration of simple classes. -/
theorem global_dimension_sum :
    FiniteTensorCategory.globalFPDim k C = ∑ i : I, dC (of i.rep) * dC (of (P.obj i)) := by
  have eft : fc = @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k)) :=
    Subsingleton.elim _ _
  subst fc
  let : Fintype I := @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k))
  change (SimpleProjectiveCovers.choose k C).categoryFPDim k = _
  rw [SimpleProjectiveCovers.categoryFPDim_eq k _ P]
  unfold SimpleProjectiveCovers.categoryFPDim
  simp only [P.fpDim_eq_dimensionCharacter k]

omit fc fd in
/-- The global dimension is a strictly positive real number, including
when projective covers have more than one composition factor. -/
theorem global_dimension_pos : 0 < FiniteTensorCategory.globalFPDim k D := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite J
  have := RingCategory.simpleUnit (C := D) k
  let : Nonempty J := ⟨SimpleClass.of (𝟙_ D)⟩
  let Q := SimpleProjectiveCovers.choose k D
  rw [global_dimension_sum k Q]
  exact Finset.sum_pos (fun j _ => mul_pos (simple_dim_pos k j)
    (fpDim_of_pos k _ ((Q.isCover j).indecomposable k).1)) Finset.univ_nonempty

include q in
/-- The scale is determined by the total dimension of the image, since
the quasi-tensor functor preserves dimensions of actual objects. -/
theorem regularWeight_eq (dom : IsDominant F) (Y : D) :
    W Y = (FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D) *
      dD (of Y) := by
  obtain ⟨c, hc⟩ := q.exists_regularWeight_scalar k P dom
  let Q := SimpleProjectiveCovers.choose k D
  have col (i : I) :
      (∑ j : J, (Module.finrank k (F.obj (P.obj i) ⟶ j.rep) : ℝ) * dD (of (Q.obj j))) =
        dC (of (P.obj i)) := by
    have := q.projective_image_cover k P dom i
    exact (projective_dimension k Q _).trans (q.fpDim_map k _)
  have total : FiniteTensorCategory.globalFPDim k C = c * FiniteTensorCategory.globalFPDim k D := by
    rw [global_dimension_sum k P, global_dimension_sum k Q]
    calc
      _ = ∑ j : J, W j.rep * dD (of (Q.obj j)) := by
        simp only [regularWeight, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ (α := J))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← col i, Finset.mul_sum]
        simp only [mul_assoc]
      _ = _ := by simp only [hc, Finset.mul_sum, mul_assoc]
  rw [hc, (div_eq_iff (global_dimension_pos (D := D) k).ne').mpr total]

omit fc fd in
include q in
/-- EGNO 6.2.1 in the coordinates of the projective covers. For every target
simple `j`, its coefficient in `F(R_C)` is the ratio of global dimensions
times its coefficient in `R_D`. -/
theorem regularObjectImage (dom : IsDominant F) (j : SimpleClass D) :
    letI := FiniteAbelianCategory.finite_simples (k := k) (C := C)
    letI := Fintype.ofFinite (SimpleClass C)
    let A := SimpleProjectiveCovers.choose k C
    (∑ i : I, A.fpDim k i.rep * (Module.finrank k (F.obj (A.obj i) ⟶ j.rep) : ℝ)) =
      FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D *
        FiniteTensorCategory.fpDim k j.rep := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let A := SimpleProjectiveCovers.choose k C
  let Q := SimpleProjectiveCovers.choose k D
  change (∑ i : I, A.fpDim k i.rep * (Module.finrank k (F.obj (A.obj i) ⟶ j.rep) : ℝ)) =
    _ * Q.fpDim k j.rep
  simp only [A.fpDim_eq_dimensionCharacter k, Q.fpDim_eq_dimensionCharacter k]
  exact q.regularWeight_eq k A dom j.rep

end CatLib.QuasiTensorStructure
