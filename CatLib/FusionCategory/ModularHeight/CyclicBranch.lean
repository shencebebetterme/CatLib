/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:56:47 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Cyclic
public import CatLib.FusionCategory.ModularHeight.Branch
public import CatLib.TensorCategory.Condensation.FreeLocal
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.Modular.MugerCriterion

/-! # Coset support and orthogonality of the four local branches -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open CategoryTheory MonoidalCategory AbelianThreeCocycle FusionCenter Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1600000

variable (N : ℕ) [NeZero N]
local notation "v" => cocycle N
local notation "R" => Mon.X (regular N)
attribute [local instance] braidedFusion commutative Abelian.hasFiniteBiproducts

theorem pointed : IsPointedTensorCategory (C := Ambient N) :=
  PointedTensorCategory.pointed (k := ℂ) inferInstance

theorem nondegenerate : IsMugerNondegenerate (Ambient N) :=
  (RibbonModel.ribbon (v)).isModular_iff_isMugerNondegenerate.mp
    (RibbonModel.isModular (v) (metric N))

def degrees : G N ≃* (Skeleton (Ambient N))ˣ :=
  TwistedGradedVec.gradingGroupEquiv _ (Laws.pentagon (v).property)

def degreeIso (a : G N) :
    (fromSkeleton (Ambient N)).obj (degrees N a).val ≅ RibbonModel.line (v) a :=
  (fromSkeleton _).mapIso (eqToIso
    (TwistedGradedVec.gradingGroupEquiv_val (Laws.pentagon (v).property) a)) ≪≫
    fromSkeletonToSkeletonIso _

section
open GradedVec
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive

theorem central (i : ℕ) : Centralizes (RibbonModel.line (v) (label N i)) R := by
  apply ObjectProperty.hom_ext
  apply homogeneousTensor_ext
  intro a b x y
  let V := (supportedLines ℂ (L N : Set (G N)) (Set.toFinite _)).obj
  let X := (line ℂ (label N i)).obj
  change (GradedVec.crossing (v).val.2 V X).app ⟨a*b⟩
    ((GradedVec.crossing (v).val.2 X V).app _ (pureTensor X V rfl x y)) =
    pureTensor X V rfl x y
  rw [crossing_pure, map_smul, crossing_pure, smul_smul]
  by_cases ha : label N i = a
  · subst a
    by_cases hb : b ∈ L N
    · have h := label_orthogonal N i b hb
      change (v).val.2 (label N i * b) (label N i * b) /
        ((v).val.2 (label N i) (label N i) * (v).val.2 b b) = 1 at h
      rw [diagonal_mul (v).property, mul_div_cancel_left] at h
      rw [← Units.val_mul, h, Units.val_one, one_smul]
    · simp [SubgroupAlgebra.off_zero (L N) (Set.toFinite _) hb y]
  · simp [@Subsingleton.elim _ (line_off ℂ ha) x 0]

end

/-- The local module induced from the line of degree `iN`. -/
def branch (i : ℕ) : LocalModules R :=
  ⟨(rightModuleMonad R).free.obj (RibbonModel.line (v) (label N i)),
    (isLocalModule_free_iff _ _).mpr (central N i)⟩

/-- The object underlying the induced local module contains exactly one copy
of each degree in its coset. -/
theorem branch_multiplicity (i : ℕ) (a : G N) :
    Module.finrank ℂ (RibbonModel.line (v) a ⟶ (branch N i).obj.A) =
      if a / label N i ∈ L N then 1 else 0 := by
  let X := RibbonModel.line (v) (label N i)
  let Y := RibbonModel.line (v) (a / label N i)
  let e : X ⊗ Y ≅ RibbonModel.line (v) a :=
    RibbonModel.tensorLines _ _ _ ≪≫ eqToIso (by rw [mul_div_cancel])
  let := (pointed N X inferInstance).isEquivalence_tensorLeft
  let ff := Functor.FullyFaithful.ofFullyFaithful (tensorLeft X)
  let l := LinearEquiv.ofBijective ((tensorLeft X).mapLinearMap ℂ) (ff.map_bijective Y R)
  exact (Linear.homCongr ℂ e.symm (Iso.refl (X ⊗ R))).finrank_eq.trans
    (l.finrank_eq.symm.trans (multiplicity N _))

theorem gradedHom (X Y : Ambient N) :
    Module.finrank ℂ (X ⟶ Y) = ∑ a : G N, Module.finrank ℂ (RibbonModel.line (v) a ⟶ Y) *
      Module.finrank ℂ (RibbonModel.line (v) a ⟶ X) := by
  let := Fintype.ofEquiv (G N) (RibbonModel.labels (v))
  have h := hom_finrank_map_eq_sum_simples ℂ (𝟭 (Ambient N)) X Y
  change Module.finrank ℂ (X ⟶ Y) = ∑ i : SimpleClass (Ambient N),
    Module.finrank ℂ (i.rep ⟶ Y) * Module.finrank ℂ (X ⟶ i.rep) at h
  rw [h, ← Equiv.sum_comp (RibbonModel.labels (v))]
  apply Finset.sum_congr rfl
  intro g _
  let i := RibbonModel.labels (v) g
  let e : i.rep ≅ RibbonModel.line (v) g := SimpleClass.repOfIso _
  rw [← simple_hom_finrank_swap ℂ i.rep X,
    (Linear.homCongr ℂ e (Iso.refl X)).finrank_eq,
    (Linear.homCongr ℂ e (Iso.refl Y)).finrank_eq]

theorem same_coset {i j : Fin 4} {a : G N} (hi : a / label N i.val ∈ L N)
    (hj : a / label N j.val ∈ L N) : i = j := by
  suffices ∀ i j : Fin 4, i ≤ j → a / label N i.val ∈ L N →
      a / label N j.val ∈ L N → i = j by
    rcases le_total i j with h|h
    · exact this i j h hi hj
    · exact (this j i h hj hi).symm
  intro x y h hx hy
  have hz := (L N).div_mem hx hy
  rw [div_div_div_cancel_left,
    show label N y.val = label N (y.val - x.val) * label N x.val by
      rw [← label_add, Nat.sub_add_cancel h], mul_div_cancel_right, label_mem_L] at hz
  omega

theorem gram (i j : Fin 4) :
    Module.finrank ℂ ((branch N i.val).obj.A ⟶ (branch N j.val).obj.A) =
      if i = j then N else 0 := by
  rw [gradedHom]
  simp_rw [branch_multiplicity]
  split
  · subst j
    rw [← Fintype.sum_subtype_add_sum_subtype (fun a => a / label N i.val ∈ L N)]
    have card : Fintype.card (Fiber N i.val) = N :=
      (Fintype.card_congr (fiberFin N i.val)).trans (Fintype.card_fin _)
    have eq₁ (x : Fiber N i.val) : (if x.val / label N i.val ∈ L N then 1 else 0 : ℕ) = 1 := by
      simp [x.property]
    have eq₂ (x : {a : G N // a / label N i.val ∉ L N}) :
        (if x.val / label N i.val ∈ L N then 1 else 0 : ℕ) = 0 := by
      simp [x.property]
    simpa only [eq₁, eq₂, one_mul, zero_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_zero, mul_one, add_zero] using card
  · rename_i h
    apply Finset.sum_eq_zero
    intro a _
    split <;> split <;> try simp
    exact (h (same_coset N ‹a / label N i.val ∈ L N› ‹a / label N j.val ∈ L N›)).elim

end CatLib.CyclicMetric
