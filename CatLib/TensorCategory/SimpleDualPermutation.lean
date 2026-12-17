/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:11:43 +08:00
-/
module

public import CatLib.TensorCategory.GrothendieckDimension
public import CatLib.TensorCategory.Pivotal.Basic
public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # One-sided duals of simple objects (EGNO 4.2.11)

A one-sided dual preserves Frobenius–Perron dimension. If a dual of a
simple is not simple, take such a counterexample of least dimension.
The smaller simples are permuted by duality, so a simple subobject of
the offending dual is itself a dual. Transposition now contradicts
Schur's lemma. Only finiteness of the set of simple classes is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing

open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C]

local notation "R" => GrothendieckRing C

section
variable [MultiringCategory k C]

/-- Duality defines a ring map to the opposite ring, sending `[X]` to
`[Xᘁ]`. Its construction requires neither split simples nor semisimplicity. -/
def dualHom : R →+* Rᵐᵒᵖ :=
  lift (fun X : C => MulOpposite.op (of (Xᘁ : C)))
    (fun e => congrArg MulOpposite.op (of_iso (dualIso e).symm))
    (fun S h => by
      have a := of_shortExact _ (rightDual_shortExact k S h)
      change of (S.X₂ᘁ) = of (S.X₃ᘁ) + of (S.X₁ᘁ) at a
      rw [a, add_comm, MulOpposite.op_add])
    (fun X Y => by rw [of_iso (rightDualTensorIso X Y), of_tensor, MulOpposite.op_mul])
    (by
      let u : ((𝟙_ C)ᘁ : C) ≅ 𝟙_ C :=
        rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
      rw [of_iso u, of_unit, MulOpposite.op_one])

@[simp] theorem dualHom_of (X : C) : dualHom k (of X) = MulOpposite.op (of (Xᘁ : C)) :=
  lift_of ..

end

variable [RingCategory k C] [Fintype (SimpleClass C)]
local notation "B" => compositionPositiveBasis (C := C) k

/-- Every actual object has nonnegative Frobenius–Perron dimension. -/
theorem fpDim_of_nonneg (X : C) : 0 ≤ (B).fpDim (of X) := by
  rw [PositiveBasis.fpDim_eq_sum_coordinates]
  refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
  · exact_mod_cast (show 0 ≤ (B).basis.repr (of X) i from coordinates_nonneg k X i)
  · exact ((B).fpDim_basis_pos (compositionPositiveBasis_isUnital k)
      (compositionPositiveBasis_isTransitive k) i).le

/-- Nonzero objects have strictly positive Frobenius–Perron dimension. -/
theorem fpDim_of_pos (X : C) (hX : ¬ IsZero X) : 0 < (B).fpDim (of X) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  cases s with
  | zero h => exact (hX h).elim
  | snoc S h simple _ =>
    rw [of_shortExact S h, map_add]
    apply add_pos_of_nonneg_of_pos (fpDim_of_nonneg k S.X₁)
    have hd := (B).fpDim_basis_pos (compositionPositiveBasis_isUnital k)
      (compositionPositiveBasis_isTransitive k) (SimpleClass.of S.X₃)
    change 0 < (B).fpDim (compositionBasis k _) at hd
    rwa [compositionBasis_apply, of_iso (SimpleClass.repOfIso S.X₃)] at hd

/-- Dualization preserves Frobenius–Perron dimension, even before the
existence of opposite-side duals is known. -/
theorem fpDim_dual (X : C) : (B).fpDim (of (Xᘁ : C)) = (B).fpDim (of X) := by
  have u := compositionPositiveBasis_isUnital (C := C) k
  have t := compositionPositiveBasis_isTransitive (C := C) k
  let χ := ((B).fpDimRingHom u t).fromOpposite (fun _ _ => Commute.all _ _)
  let ψ := Complex.ofRealHom.comp (χ.comp (dualHom k))
  have h (i : SimpleClass C) : ∃ a : ℝ, 0 ≤ a ∧ ψ ((B).basis i) = (a : ℂ) := by
    refine ⟨_, fpDim_of_nonneg k (i.repᘁ : C), ?_⟩
    change ψ (compositionBasis k i) = _
    rw [compositionBasis_apply]
    change ((B).fpDim (dualHom k (of i.rep)).unop : ℂ) = _
    rw [dualHom_of, MulOpposite.unop_op]
  have e := (B).eq_fpDim_of_nonnegative u t ψ h (of X)
  change ((B).fpDim (dualHom k (of X)).unop : ℂ) = _ at e
  rw [dualHom_of, MulOpposite.unop_op] at e
  exact Complex.ofReal_injective e

omit [Fintype (SimpleClass C)] in
include k in
/-- A monomorphism between duals of two simples identifies their classes. -/
theorem eq_of_dual_mono {i j : SimpleClass C} (f : (i.repᘁ : C) ⟶ j.repᘁ)
    [Mono f] : i = j := by
  have hf : f ≠ 0 := by
    intro h
    have hz := IsZero.of_mono_eq_zero f h
    exact (exactPairing_maps_ne_zero i.rep (i.repᘁ : C) (id_nonzero _)).1
      (((tensorLeft i.rep).map_isZero hz).eq_zero_of_tgt _)
  let e : ((i.repᘁ : C) ⟶ j.repᘁ) ≃ₗ[k] (j.rep ⟶ i.rep) :=
    Linear.homCongr k (Iso.refl _) (λ_ (j.repᘁ)).symm ≪≫ₗ
      (tensorRightHomLinearEquiv k (i.repᘁ) j.rep (j.repᘁ) (𝟙_ C)).symm ≪≫ₗ
      tensorLeftHomLinearEquiv k j.rep i.rep (i.repᘁ) (𝟙_ C) ≪≫ₗ
      Linear.homCongr k (Iso.refl _) (ρ_ i.rep)
  have := isIso_of_hom_simple (show e f ≠ 0 from (map_ne_zero_iff e e.injective).mpr hf)
  simpa using SimpleClass.of_eq_iff.mpr ⟨(asIso (e f)).symm⟩

/-- Dimension of the representative of a simple class. -/
def simpleFPDim (i : SimpleClass C) : ℝ := (B).fpDim (of i.rep)

/-- On any union of dimension levels where the chosen dual preserves
simplicity, it gives an injection, hence a permutation. -/
def restrictDual (P : ℝ → Prop)
    (h : ∀ i : SimpleClass C, P (simpleFPDim k i) → Simple (i.repᘁ : C)) :
    Equiv.Perm {i : SimpleClass C // P (simpleFPDim k i)} := by
  let f : {i : SimpleClass C // P (simpleFPDim k i)} →
      {i : SimpleClass C // P (simpleFPDim k i)} := fun i => by
    have := h i.val i.property
    refine ⟨SimpleClass.of (i.val.repᘁ : C), ?_⟩
    unfold simpleFPDim
    rw [of_iso (SimpleClass.repOfIso _), fpDim_dual]
    exact i.property
  refine Equiv.ofBijective f (Finite.injective_iff_bijective.mp ?_)
  intro i j hij
  have := h i.val i.property
  have := h j.val j.property
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (show SimpleClass.of (i.val.repᘁ : C) =
    SimpleClass.of (j.val.repᘁ : C) from congrArg Subtype.val hij)
  exact Subtype.ext (eq_of_dual_mono k e.hom)

include k in
/-- In a ring category of finite simple rank with EGNO left duals, the
dual of each simple representative is simple. -/
theorem simple_dual_rep (i : SimpleClass C) : Simple (i.repᘁ : C) := by
  by_contra hi
  let bad := Finset.univ.filter fun j : SimpleClass C => ¬ Simple (j.repᘁ : C)
  obtain ⟨j, hj, hmin⟩ := bad.exists_min_image (simpleFPDim k)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have badj := (Finset.mem_filter.mp hj).2
  have small (a : SimpleClass C) (ha : simpleFPDim k a < simpleFPDim k j) :
      Simple (a.repᘁ : C) := by
    by_contra hn
    exact ha.not_ge (hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  have nz : ¬ IsZero (j.repᘁ : C) := fun hz =>
    (exactPairing_maps_ne_zero j.rep (j.repᘁ : C) (id_nonzero _)).1
      (((tensorLeft j.rep).map_isZero hz).eq_zero_of_tgt _)
  obtain ⟨Y, sy, m, hm⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono nz
  have nc : ¬ IsZero (cokernel m) := by
    intro h
    have := Preadditive.epi_of_isZero_cokernel m h
    have := isIso_of_mono_of_epi m
    exact badj (Simple.of_iso (asIso m).symm)
  have lt : simpleFPDim k (SimpleClass.of Y) < simpleFPDim k j := by
    have ex : (ShortComplex.mk _ _ (cokernel.condition m)).ShortExact :=
      { exact := ShortComplex.exact_cokernel _ }
    unfold simpleFPDim
    rw [of_iso (SimpleClass.repOfIso Y), ← fpDim_dual k j.rep, of_shortExact _ ex, map_add]
    exact lt_add_of_pos_right _ (fpDim_of_pos k _ nc)
  let p := restrictDual k (· < simpleFPDim k j) small
  obtain ⟨a, ha⟩ := p.surjective ⟨SimpleClass.of Y, lt⟩
  have := small a.val a.property
  obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp (show SimpleClass.of (a.val.repᘁ : C) =
    SimpleClass.of Y from congrArg Subtype.val ha)
  exact a.property.ne (congrArg (simpleFPDim k) (eq_of_dual_mono k (e.hom ≫ m)))

/-- EGNO 4.2.11. Dualization permutes each fixed FP-dimension level of
the simple classes. Mathlib calls the book's left dual a right dual. -/
def simpleDualPermutation (d : ℝ) :
    Equiv.Perm {i : SimpleClass C // simpleFPDim k i = d} :=
  restrictDual k (· = d) fun i _ => simple_dual_rep k i

theorem simpleDualPermutation_apply (d : ℝ)
    (i : {i : SimpleClass C // simpleFPDim k i = d}) :
    (simpleDualPermutation k d i).val =
      @SimpleClass.of _ _ _ (i.val.repᘁ) (simple_dual_rep k i.val) := rfl

end CatLib.GrothendieckRing
