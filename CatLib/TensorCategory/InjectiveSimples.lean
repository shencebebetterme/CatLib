/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:58:29 +08:00
-/
module

public import CatLib.TensorCategory.DominantEquivalence
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import CatLib.TensorCategory.Exactness.TensorImages

/-! # Fully faithful tensor functors preserve simple objects (EGNO 6.3.1)

Only the source is assumed finite. In place of a dimension character on the
target, we use the length of the tensor product with the image of the regular
projective. Both this additive function and the subadditive regular Hom weight
scale by FP dimension under tensoring by an image. Their ratio on simples has
finite support, so a maximum exists even if the target has infinitely many
simples. Rigidity propagates the maximum to the unit and then to every image.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory GrothendieckRing QuasiTensorStructure
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

namespace InjectiveSimples

variable (k : Type*) [Field k] {D : Type*} [Category* D] [TensorCategory k D]

/-- The sum of the composition multiplicities, extended to virtual objects. -/
private def lengthMap : GrothendieckRing D →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ (fun _ : SimpleClass D => (1 : ℤ))).comp
    (coordinates k).toLinearMap

private theorem lengthMap_of {Y : D} (s : ObjectCompositionSeries Y) :
    lengthMap k (of Y) = s.length := by
  induction s with
  | @zero Z hz =>
    rw [← ofCoordinates_class k Z, objectGrothendieckClass_zero k hz, map_zero, map_zero]
    rfl
  | snoc S h simple prev ih =>
    have one : lengthMap k (of S.X₃) = 1 := by
      simp [lengthMap, coordinates_of, objectGrothendieckClass_simple]
    rw [of_shortExact S h, map_add, ih, one]
    simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors]

private theorem lengthMap_nonneg (Y : D) : 0 ≤ lengthMap k (of Y) := by
  rw [lengthMap_of k (LocallyFinite.finite_length (k := k) Y).some]
  positivity

private theorem lengthMap_pos (Y : D) (nz : ¬ IsZero Y) : 0 < lengthMap k (of Y) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) Y
  rw [lengthMap_of k s]
  cases s with
  | zero hz => exact (nz hz).elim
  | snoc => simp [ObjectCompositionSeries.length, ObjectCompositionSeries.factors]

variable [IsAlgClosed k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [IsTensorFunctor k F]
    [fc : Fintype (SimpleClass C)] (P : SimpleProjectiveCovers C)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass D
local notation "d" => dimensionCharacter (C := C) k
local notation "W" => regularWeight k P F
local notation "q" => IsTensorFunctor.toQuasiTensorStructure k F
local notation "hs" => split_of_isAlgClosed C k

private def lengthFunctional (Y : D) : ProjectiveGrothendieckGroup C →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap {
    toFun z := lengthMap k (of Y * (q).grothendieckMap k (SimpleProjectiveCovers.cartanMap k z))
    map_zero' := by simp
    map_add' := by intros; simp only [map_add, mul_add] }

/-- Length after tensoring by the image of the regular virtual projective. -/
private def lengthWeight (Y : D) : ℝ :=
  P.regularPairing k (lengthFunctional k F Y)

local notation "L" => lengthWeight k F P

private theorem lengthWeight_sum (Y : D) :
    L Y = ∑ i : I, (lengthMap k (of (Y ⊗ F.obj (P.obj i))) : ℝ) * d (of i.rep) := by
  unfold lengthWeight SimpleProjectiveCovers.regularPairing
  refine Finset.sum_congr rfl fun i _ => ?_
  change (lengthMap k (of Y * (q).grothendieckMap k
    (SimpleProjectiveCovers.cartanMap k (P.projectiveClass k (P.obj i)))) : ℝ) * _ = _
  rw [P.cartanMap_cover k, (q).grothendieckMap_of k, of_tensor]

private theorem lengthWeight_tensor (Y : D) (X : C) :
    L (Y ⊗ F.obj X) = d (of X) * L Y := by
  unfold lengthWeight
  rw [← (P.regularPairing_action k (of X) (lengthFunctional k F Y)).1]
  congr 1
  apply LinearMap.ext
  intro z
  change lengthMap k (of (Y ⊗ F.obj X) * (q).grothendieckMap k
    (SimpleProjectiveCovers.cartanMap k z)) = lengthMap k (of Y * (q).grothendieckMap k
      (SimpleProjectiveCovers.cartanMap k (P.leftRepresentation k hs (of X) z)))
  rw [(P.cartanMap_action k (of X) z).1, map_mul ((q).grothendieckMap k), (q).grothendieckMap_of, of_tensor, mul_assoc]

private theorem lengthWeight_add (S : ShortComplex D) (h : S.ShortExact) :
    L S.X₂ = L S.X₁ + L S.X₃ := by
  simp only [lengthWeight_sum, of_tensor, of_shortExact S h, add_mul, map_add, Int.cast_add,
    Finset.sum_add_distrib]

private theorem lengthWeight_iso {U V : D} (e : U ≅ V) : L U = L V := by
  simp only [lengthWeight_sum, of_tensor, of_iso e]

omit [IsAlgClosed k] fc in
include k in
private theorem exists_unit_quotient :
    ∃ i : I, ∃ f : F.obj (P.obj i) ⟶ 𝟙_ D, Epi f := by
  have := RingCategory.simpleUnit (C := C) k
  let u := SimpleClass.of (𝟙_ C)
  have eu := SimpleClass.repOfIso (𝟙_ C)
  have seq := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (P.π u))
    (inferInstanceAs (Mono (kernel.ι (P.π u)))) (P.isCover u).epi
  have : Epi (F.map (P.π u)) := ((q).exactSeq _ seq).epi_g
  exact ⟨u, F.map (P.π u) ≫ (F.mapIso eu).hom ≫ (q).unitIso.inv, inferInstance⟩

private theorem lengthWeight_pos (Y : D) (nz : ¬ IsZero Y) : 0 < L Y := by
  obtain ⟨u, f, ep⟩ := exists_unit_quotient k F P
  have : Epi (Y ◁ f) := by simpa using MultiringCategory.epi_tensorHom k (𝟙 Y) f
  have ne : ¬ IsZero (Y ⊗ F.obj (P.obj u)) := fun z =>
    nz (IsZero.of_epi_eq_zero (Y ◁ f ≫ (ρ_ Y).hom) (z.eq_zero_of_src _))
  rw [lengthWeight_sum]
  refine Finset.sum_pos' (fun i _ => mul_nonneg ?_ (fpDim_of_nonneg k _))
    ⟨u, Finset.mem_univ _, mul_pos ?_ (fpDim_of_pos k _ (Simple.not_isZero _))⟩
  · exact_mod_cast lengthMap_nonneg k _
  · exact_mod_cast lengthMap_pos k _ ne

omit [IsAlgClosed k] [F.Additive] [F.Monoidal] [IsTensorFunctor k F] in
private theorem exists_nonzero_of_pos {Y : D} (pos : 0 < W Y) :
    ∃ i : I, ∃ f : F.obj (P.obj i) ⟶ Y, f ≠ 0 := by
  by_contra! zero
  have (i : I) : Subsingleton (F.obj (P.obj i) ⟶ Y) :=
    ⟨fun f g => (zero i f).trans (zero i g).symm⟩
  simp [regularWeight, Module.finrank_zero_of_subsingleton] at pos

omit [IsAlgClosed k] in
private theorem weight_unit_pos : 0 < W (𝟙_ D) := by
  have := RingCategory.simpleUnit (C := D) k
  obtain ⟨u, f, ep⟩ := exists_unit_quotient k F P
  have : Nontrivial (F.obj (P.obj u) ⟶ 𝟙_ D) :=
    ⟨f, 0, fun eq => Simple.not_isZero _ (IsZero.of_epi_eq_zero f eq)⟩
  unfold regularWeight
  refine Finset.sum_pos' (fun i _ => mul_nonneg (fpDim_of_nonneg k _) (by positivity))
    ⟨u, Finset.mem_univ _, mul_pos (fpDim_of_pos k _ (Simple.not_isZero _)) ?_⟩
  exact_mod_cast (show 0 < Module.finrank k (F.obj (P.obj u) ⟶ 𝟙_ D) from Module.finrank_pos)

/-- Only the composition factors of images of projective covers can have
positive Hom weight. The maximum is attained on this finite set. -/
private theorem exists_max_ratio :
    ∃ (Y : D) (c : ℝ), 0 < c ∧ 0 < W Y ∧ W Y = c * L Y ∧ ∀ Z : D, W Z ≤ c * L Z := by
  have := RingCategory.simpleUnit (C := D) k
  let s (i : I) := (LocallyFinite.finite_length (k := k) (F.obj (P.obj i))).some
  let support := Finset.univ.biUnion (fun i : I => (s i).factors.toFinset)
  have mem (U : D) [Simple U] (pos : 0 < W U) : SimpleClass.of U ∈ support := by
    obtain ⟨i, f, nf⟩ := exists_nonzero_of_pos k F P pos
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((s i).mem_factors_of_nonzero nf)⟩
  have unit := weight_unit_pos k F P
  obtain ⟨j, _, hj⟩ := support.exists_max_image (fun i : J => W i.rep / L i.rep)
    ⟨_, mem _ unit⟩
  let c := W j.rep / L j.rep
  have bound (U : D) [Simple U] (pos : 0 < W U) : W U / L U ≤ c := by
    have m := hj _ (mem U pos)
    rw [weight_iso k P (SimpleClass.repOfIso U),
      lengthWeight_iso k F P (SimpleClass.repOfIso U)] at m
    exact m
  have pos : 0 < c := lt_of_lt_of_le (div_pos unit
    (lengthWeight_pos k F P _ (Simple.not_isZero _))) (bound _ unit)
  have lj := lengthWeight_pos k F P j.rep (Simple.not_isZero _)
  have eq : W j.rep = c * L j.rep := (div_mul_cancel₀ _ lj.ne').symm
  refine ⟨j.rep, c, pos, eq.symm ▸ mul_pos pos lj, eq, fun Z => ?_⟩
  obtain ⟨t⟩ := LocallyFinite.finite_length (k := k) Z
  induction t with
  | @zero U hz =>
    have (i : I) := (hz.unique_from (F.obj (P.obj i))).some
    have eq0 : of U = 0 := by
      rw [← ofCoordinates_class k U, objectGrothendieckClass_zero k hz, map_zero]
    simp [regularWeight, Module.finrank_zero_of_subsingleton, lengthWeight_sum, of_tensor, eq0]
  | snoc S h simple _ ih =>
    rw [lengthWeight_add k F P S h, mul_add]
    refine (regularWeight_le k P S h).trans (add_le_add ih ?_)
    have l := lengthWeight_pos k F P S.X₃ (Simple.not_isZero _)
    by_cases nz : 0 < W S.X₃
    · exact (div_le_iff₀ l).mp (bound _ nz)
    · exact (le_of_not_gt nz).trans (mul_pos pos l).le

/-- Being maximal is inherited by subobjects. -/
private theorem equality_of_mono (c : ℝ) (b : ∀ Y : D, W Y ≤ c * L Y)
    {U V : D} (m : U ⟶ V) [Mono m] (eq : W V = c * L V) : W U = c * L U := by
  have ex := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact m)
    (inferInstanceAs (Mono m)) (inferInstanceAs (Epi (cokernel.π m)))
  have sub := regularWeight_le (F := F) k P _ ex
  have add := lengthWeight_add k F P _ ex
  simp only [ShortComplex.cokernelSequence] at sub add
  rw [eq, add, mul_add] at sub
  linarith [b U, b (cokernel m)]

private theorem equality_tensor_dual (c : ℝ) {Y : D} (eq : W Y = c * L Y) (X : C) :
    W (Y ⊗ (F.obj X)ᘁ) = c * L (Y ⊗ (F.obj X)ᘁ) := by
  let e : ((F.obj X)ᘁ : D) ≅ F.obj (Xᘁ : C) :=
    rightDualIso (RightRigidCategory.rightDual (F.obj X)).exact (mapExactPairing F X (Xᘁ : C))
  have dual : d (of (Xᘁ : C)) = d (of X) := GrothendieckRing.fpDim_dual k X
  rw [(q).regularWeight_tensor k P, eq, lengthWeight_iso k F P (Iso.refl Y ⊗ᵢ e),
    lengthWeight_tensor, dual]
  ring

/-- Every nonzero subobject of an image receives a nonzero morphism from
the image of a projective cover. This step does not require fullness. -/
private theorem exists_nonzero_to_subobject {X : C} {U : D} (m : U ⟶ F.obj X)
    [Mono m] (nz : m ≠ 0) : ∃ i : I, ∃ f : F.obj (P.obj i) ⟶ U, f ≠ 0 := by
  obtain ⟨Y, c, hc, hy, eq, bound⟩ := exists_max_ratio k F P
  obtain ⟨i, f, nf⟩ := exists_nonzero_of_pos k F P hy
  have := RingCategory.simpleUnit (C := D) k
  let T := F.obj (P.obj i)
  let e := tensorRightHomLinearEquiv k (𝟙_ D) T (Tᘁ) Y
  have nf' : (λ_ T).hom ≫ f ≠ 0 := by
    intro h
    exact nf (by simpa using congrArg (fun g => (λ_ T).inv ≫ g) h)
  have mono := mono_of_nonzero_from_simple (show e ((λ_ T).hom ≫ f) ≠ 0 from
    fun h => nf' (e.injective (h.trans e.map_zero.symm)))
  have unit := equality_of_mono k F P c bound (e ((λ_ T).hom ≫ f))
    (equality_tensor_dual k F P c eq (P.obj i))
  have im := equality_tensor_dual k F P c unit (ᘁX : C)
  let t : ((F.obj (ᘁX : C))ᘁ : D) ≅ F.obj X :=
    rightDualIso (RightRigidCategory.rightDual (F.obj (ᘁX : C))).exact
      (mapExactPairing F (ᘁX : C) X)
  let u := (λ_ _).trans t
  rw [weight_iso k P u, lengthWeight_iso k F P u] at im
  apply exists_nonzero_of_pos k F P
  rw [equality_of_mono k F P c bound m im]
  exact mul_pos hc (lengthWeight_pos k F P U (fun z => nz (z.eq_zero_of_src m)))

end InjectiveSimples

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] [IsTensorFunctor k F] [F.Full]

include k in
/-- EGNO 6.3.1. A fully faithful tensor functor out of a finite tensor
category sends simples to simples, even in a merely locally finite target. -/
theorem IsTensorFunctor.simple_obj_of_full (X : C) [Simple X] : Simple (F.obj X) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  refine ⟨fun {U} m mono => ⟨fun iso zero => ?_, fun nz => ?_⟩⟩
  · have z := IsZero.of_epi_eq_zero m zero
    exact id_nonzero X (F.map_eq_zero_iff.mp (by rw [F.map_id]; exact z.eq_zero_of_src _))
  · obtain ⟨i, f, nf⟩ := InjectiveSimples.exists_nonzero_to_subobject k F P m nz
    let g := F.preimage (f ≫ m)
    have eq : F.map g = f ≫ m := F.map_preimage _
    have ng : g ≠ 0 := by
      intro zero
      apply nf
      apply (cancel_mono m).mp
      rw [← eq, zero, F.map_zero, zero_comp]
    have eg := epi_of_nonzero_to_simple ng
    have seq := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact g)
      (inferInstanceAs (Mono (kernel.ι g))) eg
    have ep : Epi (F.map g) := ((IsTensorFunctor.toQuasiTensorStructure k F).exactSeq _ seq).epi_g
    rw [eq] at ep
    have := epi_of_epi f m
    exact isIso_of_mono_of_epi m

end CatLib
