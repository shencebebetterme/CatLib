/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:37:12 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OrbitWeight
public import CatLib.TensorCategory.Factorization.Properties

/-! # The common fusion subcategory and the regular product coefficient -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]

/-- The intersection is fusion when each of its objects is semisimple. -/
def FusionIntersection (i : A ⥤ B) (j : C ⥤ B) : Prop :=
  ∀ Z, i.essImage Z → j.essImage Z → IsFiniteSemisimple Z

variable (d : FusionIntersection (k := k) i j)

include d in
/-- A map from a projective cover in one factor into the other factor
factors through the simple top, since its image is semisimple. -/
theorem FusionIntersection.cover_rank {X Y : A} {p : X ⟶ Y} [Simple Y]
    (a : IsProjectiveCover p) {Z : B} (z : j.essImage Z) :
    Module.finrank k (i.obj Y ⟶ Z) = Module.finrank k (i.obj X ⟶ Z) := by
  let := TensorFunctor.colimits k (F := i)
  let := a.epi
  refine (LinearEquiv.ofBijective (Linear.leftComp k Z (i.map p))
    ⟨fun _ _ t => (cancel_epi (i.map p)).mp t,?_⟩).finrank_eq
  intro f
  have b := IsTensorFunctor.essImage_of_epi k i (factorThruImage f)
  have c := (TensorFunctor.image_subcategory k j).subquotient
    ⟨image f,image.ι f,𝟙 _,inferInstance,inferInstance⟩ z
  have r := d _ b c
  obtain ⟨U,⟨e⟩⟩ := b
  obtain ⟨n,V,s,⟨u⟩⟩ := (Exact.semisimple_image (k := k) i U).mp (r.of_iso e)
  let g := i.preimage (factorThruImage f ≫ e.inv)
  choose v hv using fun x => (a.homToSimpleEquiv k (V x)).surjective (g ≫ u.hom ≫ biproduct.π V x)
  have eq : p ≫ biproduct.lift v = g ≫ u.hom := by
    apply biproduct.hom_ext
    intro x
    rw [Category.assoc,biproduct.lift_π,Category.assoc]
    exact hv x
  refine ⟨i.map (biproduct.lift v ≫ u.inv) ≫ e.hom ≫ image.ι f,?_⟩
  change i.map p ≫ i.map _ ≫ e.hom ≫ image.ι f = f
  rw [← Category.assoc,← i.map_comp,← Category.assoc p,eq,Category.assoc g,u.hom_inv_id,
    Category.comp_id]
  simp [g]

variable [Fintype (SimpleClass A)] [Fintype (SimpleClass C)]
local notation "P" => SimpleProjectiveCovers.choose k A
local notation "Q" => SimpleProjectiveCovers.choose k C
local notation "w" => pairWeight (k := k) i j
variable (h : TwoSidedExact (k := k) i j)

/-- Dimension of the fusion intersection, enumerated in the first factor. -/
def intersectionDim (i : A ⥤ B) (j : C ⥤ B) : ℝ :=
  ∑ x : SimpleClass A with j.essImage (i.obj x.rep), fpDim k x.rep ^ 2

theorem weight_simple (Z : B) [Simple Z] :
    weight (k := k) j Z = if j.essImage Z then fpDim k Z else 0 := by
  split
  · rename_i hz
    obtain ⟨X,⟨e⟩⟩ := hz
    rw [← weight_iso j e,← fpDim_iso k e,(IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k,
      (Q).fpDim_sum_hom k]
    simp only [weight,rank_map (k := k) j]
  · rename_i hz
    apply Finset.sum_eq_zero
    intro y _
    have : Subsingleton (j.obj ((Q).obj y) ⟶ Z) := by
      apply subsingleton_of_forall_eq 0
      intro f
      by_contra nf
      let := epi_of_nonzero_to_simple nf
      exact hz (IsTensorFunctor.essImage_of_epi k j f)
    simp [Module.finrank_zero_of_subsingleton]


omit [Fintype (SimpleClass A)] [Fintype (SimpleClass C)] in
include d in
theorem FusionIntersection.pair_unit (x : SimpleClass A) (y : SimpleClass C) :
    Module.finrank k (i.obj ((P).obj x) ⊗ j.obj ((Q).obj y) ⟶ 𝟙_ B) =
      Module.finrank k (j.obj ((Q).obj y) ⟶ (ᘁ(i.obj x.rep) : B)) := by
  let Y := j.obj ((Q).obj y)
  have z := (TensorFunctor.image_subcategory k j).dual (X := Y) ⟨_,⟨Iso.refl _⟩⟩
  rw [(tensorRightHomLinearEquiv k _ Y (Yᘁ) _).finrank_eq,
    (Linear.homCongr k (Iso.refl _) (λ_ (Yᘁ : B))).finrank_eq,
    ← d.cover_rank ((P).isCover x) z.2,
    ← (Linear.homCongr k (Iso.refl _) (λ_ (Yᘁ : B))).finrank_eq,
    ← (tensorRightHomLinearEquiv k _ Y (Yᘁ) _).finrank_eq,
    (tensorLeftHomLinearEquiv k Y (ᘁ(i.obj x.rep)) (i.obj x.rep) _).finrank_eq,
    (Linear.homCongr k (Iso.refl _) (ρ_ _)).finrank_eq]

attribute [local instance 2000] RightRigidCategory.rightDual

include d in
/-- Only the common simples contribute to the coefficient at the unit. -/
theorem FusionIntersection.unit_weight :
    w (𝟙_ B) = intersectionDim (k := k) i j := by
  rw [pairWeight,intersectionDim,Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  let X := i.obj x.rep
  let := IsTensorFunctor.simple_obj_of_full k i x.rep
  let := simple_leftDual_of_simple k X
  have a : (∑ y : SimpleClass C,
      (Module.finrank k (i.obj ((P).obj x) ⊗ j.obj ((Q).obj y) ⟶ 𝟙_ B) : ℝ) *
        fpDim k x.rep * fpDim k y.rep) = weight (k := k) j (ᘁX) * fpDim k x.rep := by
    rw [weight,Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [d.pair_unit,mul_right_comm]
  let e := rightDualIso (HasRightDual.exact (X := (ᘁX : B))) (HasLeftDual.exact (Y := X))
  have b : j.essImage (ᘁX : B) ↔ j.essImage X := by
    have t := TensorFunctor.image_subcategory k j
    exact ⟨fun z => t.subquotient ⟨_,e.inv,𝟙 _,inferInstance,inferInstance⟩ (t.dual z).2,
      fun z => (t.dual z).1⟩
  have c : fpDim k (ᘁX : B) = fpDim k x.rep := by
    let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
    let := Fintype.ofFinite (SimpleClass B)
    have u : fpDim k ((ᘁX)ᘁ : B) = fpDim k (ᘁX : B) := by
      rw [fpDim_eq_dimensionCharacter,fpDim_eq_dimensionCharacter]
      exact GrothendieckRing.fpDim_dual k (ᘁX : B)
    exact u.symm.trans ((fpDim_iso k e).trans
      ((IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k x.rep))
  rw [a,weight_simple,b,c]
  simp [X,ite_mul,sq]

include d h in
/-- Basak–Gelaki, Proposition 3.7, for an arbitrary fusion intersection. -/
theorem FusionIntersection.dimension [Fintype (SimpleClass B)] :
    globalFPDim k A * globalFPDim k C =
      orbitDim (k := k) i j * intersectionDim (k := k) i j := by
  rw [h.dimension_weight,d.unit_weight]


include d h in
/-- Basak–Gelaki 3.8. The dimension bound is sharp precisely when
the two-sided orbit contains every simple. -/
theorem FusionIntersection.criterion :
    globalFPDim k A * globalFPDim k C / intersectionDim (k := k) i j ≤ globalFPDim k B ∧
    (globalFPDim k B = globalFPDim k A * globalFPDim k C / intersectionDim (k := k) i j ↔
      ∀ s : SimpleClass B, Orbit (k := k) i j s.rep) := by
  let := FiniteAbelianCategory.finite_simples (C := B) (k := k)
  let := Fintype.ofFinite (SimpleClass B)
  have ne : intersectionDim (k := k) i j ≠ 0 := by
    intro eq
    have f := d.dimension h
    rw [eq,mul_zero] at f
    exact (mul_pos (QuasiTensorStructure.global_dimension_pos (D := A) k)
      (QuasiTensorStructure.global_dimension_pos (D := C) k)).ne' f
  let R := Finset.univ.filter fun s : SimpleClass B => Orbit (k := k) i j s.rep
  let v (s : SimpleClass B) := fpDim k s.rep * fpDim k ((SimpleProjectiveCovers.choose k B).obj s)
  have pos (s : SimpleClass B) : 0 < v s := mul_pos (fpDim_of_nonzero k (Simple.not_isZero _))
    (fpDim_of_nonzero k (((SimpleProjectiveCovers.choose k B).isCover s).indecomposable k).1)
  have mem (s : SimpleClass B) : s ∈ R ↔ Orbit (k := k) i j s.rep := by simp [R]
  rw [d.dimension h,mul_div_cancel_right₀ _ ne,globalFPDim_eq_sum]
  refine ⟨Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
    (fun s _ _ => (pos s).le),fun eq s => ?_,fun g => ?_⟩
  · apply (mem s).mp
    by_contra n
    exact (Finset.sum_lt_sum_of_subset (f := v) (Finset.subset_univ R) (Finset.mem_univ s)
      n (pos s) (fun t _ _ => (pos t).le)).ne eq.symm
  · change _ = ∑ s ∈ R, v s
    rw [show R = Finset.univ from Finset.eq_univ_of_forall fun s => (mem s).mpr (g s)]

end CatLib.FiniteFactorization
