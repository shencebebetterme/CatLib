/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:11:32 +08:00
-/
module

public import CatLib.TensorCategory.ProjectiveActions
public import CatLib.TensorCategory.SimpleDualPermutation

/-! # The regular virtual projective of a finite tensor category (EGNO 6.1.11–12)

We compare the spectral-radius definition of §6.1 with the dimension character
on the Grothendieck ring. The projective multiplicities of §6.1.2 then compute
the two tensor actions on the regular vector. Finally the Cartan map, which
forgets projectivity, takes that vector to an ordinary regular element.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory GrothendieckRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance 2000] RightRigidCategory.rightDual

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FiniteTensorCategory k C] [ft : Fintype (SimpleClass C)]

local notation "I" => SimpleClass C
local notation "R" => GrothendieckRing C
local notation "K" => ProjectiveGrothendieckGroup C
local notation "B" => compositionPositiveBasis (C := C) k
local notation "hs" => split_of_isAlgClosed C k

/-- The Frobenius–Perron character of the ring of all virtual classes,
using composition factors, with no semisimplicity assumption. -/
def GrothendieckRing.dimensionCharacter : R →+* ℝ :=
  (B).fpDimRingHom (compositionPositiveBasis_isUnital k) (compositionPositiveBasis_isTransitive k)

local notation "D" => dimensionCharacter (C := C) k

namespace SimpleProjectiveCovers
variable (P : SimpleProjectiveCovers C)

omit [Fintype (SimpleClass C)] in
/-- The coordinates of an object are the dimensions of the spaces of maps
from the projective covers. -/
theorem coordinates_eq_multiplicity (X : C) (i : I) :
    coordinates k (of X) i = (P.multiplicity k i X : ℤ) := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  rw [coordinates_count k s, P.count_factors k s]

/-- The object dimension of §6.1.6 is the ring character of §4.5 on its class. -/
theorem fpDim_eq_dimensionCharacter (X : C) : P.fpDim k X = D (of X) := by
  have eft : ft = @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k)) :=
    Subsingleton.elim _ _
  subst ft
  let : Fintype (SimpleClass C) :=
    @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k))
  change _ = (B).fpDim (of X)
  rw [(B).fpDim_eq_spectralRadius_of_nonneg (compositionPositiveBasis_isUnital k)
    (compositionPositiveBasis_isTransitive k) (coordinates_nonneg k X)]
  have eq : (Algebra.leftMulMatrix (B).basis (of X)).map (Int.castRingHom ℂ) =
      (P.tensorMatrix k X).map (Nat.castRingHom ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    change ((coordinates k (of X * compositionBasis k j) i : ℤ) : ℂ) =
      (P.multiplicity k i (X ⊗ j.rep) : ℂ)
    rw [compositionBasis_apply, ← of_tensor, P.coordinates_eq_multiplicity k, Int.cast_natCast]
  rw [eq]
  rfl

/-- The Cartan map sends an indecomposable projective to its ordinary class. -/
def cartanMap : K →ₗ[ℤ] R :=
  Finsupp.linearCombination ℤ fun j : IndecomposableProjectiveClass C => of j.rep

/-- The columns of the Cartan map are the classes of the projective covers. -/
theorem cartanMap_cover (i : I) :
    cartanMap k (P.projectiveClass k (P.obj i)) = of (P.obj i) := by
  rw [P.projectiveClass_cover k hs]
  simp only [cartanMap, Finsupp.linearCombination_single, one_smul]
  exact of_iso (P.coverClassRepIso k i)

/-- Forgetting projectivity commutes with taking the class of any projective,
including decomposable ones. -/
theorem cartanMap_projectiveClass (Q : C) [Projective Q] :
    cartanMap k (P.projectiveClass k Q) = of Q := by
  let μ (i : I) := Module.finrank k (Q ⟶ i.rep)
  let V := fun a : (i : I) × Fin (μ i) => P.obj a.1
  have dim (j : I) : P.multiplicity k j Q = ∑ i, μ i * P.multiplicity k j (P.obj i) := by
    let e : (P.obj j ⟶ ⨁ V) ≃ₗ[k] ((i : (i : I) × Fin (μ i)) → P.obj j ⟶ V i) :=
      { toFun f i := f ≫ biproduct.π V i
        invFun f := biproduct.lift f
        left_inv f := by apply biproduct.hom_ext; intro i; simp
        right_inv f := by funext i; simp
        map_add' f g := by funext i; simp
        map_smul' r f := by funext i; simp }
    unfold multiplicity
    rw [((Linear.homCongr k (Iso.refl (P.obj j)) (P.decomposition k hs Q)).trans e).finrank_eq,
      Module.finrank_pi_fintype, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ _ : Fin (μ i), Module.finrank k (P.obj j ⟶ P.obj i)) = _
    simp
  have cover (i : I) :
      cartanMap k (Finsupp.single (P.coverClass k i) (1 : ℤ)) = of (P.obj i) := by
    rw [← P.projectiveClass_cover k hs, P.cartanMap_cover k]
  apply (coordinates k).injective
  ext j
  simp only [projectiveClass, map_sum, map_nsmul, cover, Finsupp.finsetSum_apply,
    Finsupp.coe_smul, Pi.smul_apply, P.coordinates_eq_multiplicity k]
  rw [dim j]
  simp [μ]

local notation "pcl" => P.projectiveClass k
local notation "L" => P.leftRepresentation k hs
local notation "A" => P.rightRepresentation k hs

/-- Evaluate the regular virtual projective against any integral linear
functional on the projective Grothendieck group. -/
def regularPairing (f : K →ₗ[ℤ] ℤ) : ℝ :=
  ∑ i : I, (f (pcl (P.obj i)) : ℝ) * D (of i.rep)

/-- Applying a linear functional to a family of projectives and summing
with the simple dimensions as weights allows us to read the action by
the transpose multiplicity matrix. -/
private theorem regularPairing_sum (f : K →ₗ[ℤ] ℤ) (Q Y : I → C)
    [∀ i, Projective (Q i)] (a : ℝ)
    (coeff : ∀ i j, Module.finrank k (Q i ⟶ j.rep) = P.multiplicity k i (Y j))
    (dim : ∀ j, D (of (Y j)) = a * D (of j.rep)) :
    (∑ i : I, (f (pcl (Q i)) : ℝ) * D (of i.rep)) = a * P.regularPairing k f := by
  have col (j : I) : ∑ i : I, (P.multiplicity k i (Y j) : ℝ) * D (of i.rep) =
      a * D (of j.rep) := by
    rw [← dim j]
    change _ = (B).fpDim (of (Y j))
    rw [PositiveBasis.fpDim_eq_sum_coordinates]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (coordinates k (of (Y j)) i : ℝ) * D (compositionBasis k i)
    rw [P.coordinates_eq_multiplicity k, Int.cast_natCast, compositionBasis_apply]
  simp only [projectiveClass, map_sum, map_nsmul, coeff, Int.cast_sum, nsmul_eq_mul,
    Int.cast_mul, Int.cast_natCast, Finset.sum_mul]
  rw [Finset.sum_comm, regularPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [P.projectiveClass_cover k hs]
  simp_rw [mul_right_comm _ (f (Finsupp.single (P.coverClass k j) 1) : ℝ)]
  rw [← Finset.sum_mul, col]
  ring

/-- The two tensor actions on the regular vector have the same eigenvalue.
Pairing against an arbitrary integral functional keeps the formula independent
of the choice of coordinates for the projective Grothendieck group. -/
theorem regularPairing_action (z : R) (f : K →ₗ[ℤ] ℤ) :
    P.regularPairing k (f.comp (L z)) = D z * P.regularPairing k f ∧
    P.regularPairing k (f.comp (A z).unop) = D z * P.regularPairing k f := by
  induction z using GrothendieckRing.induction_on generalizing f with
  | neg_one => simp [regularPairing]
  | add x y hx hy =>
    have add (g h : Module.End ℤ K) :
        P.regularPairing k (f.comp (g + h)) =
          P.regularPairing k (f.comp g) + P.regularPairing k (f.comp h) := by
      simp [regularPairing, add_mul, Finset.sum_add_distrib]
    rw [map_add, map_add, map_add, MulOpposite.unop_add, add, add, (hx f).1, (hy f).1,
      (hx f).2, (hy f).2, add_mul]
    exact ⟨rfl, rfl⟩
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, MulOpposite.unop_mul]
    constructor
    · change P.regularPairing k ((f.comp (L x)).comp (L y)) = _
      rw [(hy _).1, (hx f).1]
      ring
    · change P.regularPairing k ((f.comp (A y).unop).comp (A x).unop) = _
      rw [(hx _).2, (hy f).2, mul_assoc]
  | of X =>
    have (i : I) := projective_tensor_left X (P.obj i)
    have (i : I) := projective_tensor_right (P.obj i) X
    rw [P.leftRepresentation_of k hs, P.rightRepresentation_of k hs, MulOpposite.unop_op]
    constructor
    · conv_lhs => unfold regularPairing; simp only [LinearMap.comp_apply, P.leftTensor_class k hs]
      refine P.regularPairing_sum k f (fun i => X ⊗ P.obj i) (fun j => (ᘁX) ⊗ j.rep)
        (D (of X)) (fun i j => (tensorLeftHomLinearEquiv k (P.obj i) (ᘁX) X j.rep).finrank_eq)
        fun j => ?_
      rw [of_tensor, map_mul]
      have eq : D (of (ᘁX : C)) = D (of X) := by
        let e : ((ᘁX)ᘁ : C) ≅ X := rightDualIso (RightRigidCategory.rightDual (ᘁX : C)).exact
          (LeftRigidCategory.leftDual X).exact
        rw [← of_iso e]
        exact (GrothendieckRing.fpDim_dual k (ᘁX : C)).symm
      rw [eq]
    · conv_lhs => unfold regularPairing; simp only [LinearMap.comp_apply, P.rightTensor_class k hs]
      refine P.regularPairing_sum k f (fun i => P.obj i ⊗ X) (fun j => j.rep ⊗ Xᘁ)
        (D (of X)) (fun i j => (tensorRightHomLinearEquiv k (P.obj i) X (Xᘁ) j.rep).finrank_eq)
        fun j => ?_
      have eq : D (of (Xᘁ : C)) = D (of X) := GrothendieckRing.fpDim_dual k X
      rw [of_tensor, map_mul, eq, mul_comm]

omit ft in
/-- Distinct simple tops give distinct indecomposable projective classes. -/
theorem coverClass_injective : Function.Injective (P.coverClass k) := by
  intro i j h
  let e := (P.coverClassRepIso k i).symm ≪≫
    eqToIso (congrArg IndecomposableProjectiveClass.rep h) ≪≫ P.coverClassRepIso k j
  have eq := (Linear.homCongr k e (Iso.refl j.rep)).finrank_eq
  by_contra hij
  simp [P.finrank_hom_rep k hs, hij] at eq

/-- EGNO 6.1.11, first assertion. In the complex coordinates of §6.1.6,
both tensor actions of a virtual class multiply the regular object by its
Frobenius–Perron dimension. -/
theorem regularObject_action (z : R) (j : I) :
    (∑ i : I, (L z (pcl (P.obj i)) (P.coverClass k j) : ℂ) * P.regularObject k i) =
      (D z : ℂ) * P.regularObject k j ∧
    (∑ i : I, ((A z).unop (pcl (P.obj i)) (P.coverClass k j) : ℂ) * P.regularObject k i) =
      (D z : ℂ) * P.regularObject k j := by
  let f : K →ₗ[ℤ] ℤ := Finsupp.lapply (P.coverClass k j)
  have h : P.regularPairing k f = D (of j.rep) := by
    simp [regularPairing, f, P.projectiveClass_cover k hs, Finsupp.single_apply,
      (P.coverClass_injective k).eq_iff]
  obtain ⟨left, right⟩ := P.regularPairing_action k z f
  rw [h] at left right
  constructor
  · simpa [regularPairing, regularObject, f, P.fpDim_eq_dimensionCharacter k] using
      congrArg Complex.ofReal left
  · simpa [regularPairing, regularObject, f, P.fpDim_eq_dimensionCharacter k] using
      congrArg Complex.ofReal right

/-- Forgetting projectivity intertwines both actions with multiplication
in the ordinary Grothendieck ring. -/
theorem cartanMap_action (z : R) (q : K) :
    cartanMap k (L z q) = z * cartanMap k q ∧
    cartanMap k ((A z).unop q) = cartanMap k q * z := by
  induction z using GrothendieckRing.induction_on generalizing q with
  | neg_one => simp
  | add x y hx hy =>
    simp only [map_add, MulOpposite.unop_add, LinearMap.add_apply, (hx q).1, (hy q).1,
      (hx q).2, (hy q).2, add_mul, mul_add, and_self]
  | mul x y hx hy =>
    simp only [map_mul, MulOpposite.unop_mul, Module.End.mul_apply, (hx _).1, (hy _).1,
      (hx _).2, (hy _).2, mul_assoc, and_self]
  | of X =>
    rw [P.leftRepresentation_of k hs, P.rightRepresentation_of k hs, MulOpposite.unop_op]
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha.1, ha.2, hb.1, hb.2, mul_add, add_mul, and_self]
    | single j n =>
      obtain ⟨i, rfl⟩ := P.coverClass_surjective k j
      have := projective_tensor_left X (P.obj i)
      have := projective_tensor_right (P.obj i) X
      rw [← Finsupp.smul_single_one, ← P.projectiveClass_cover k hs]
      simp only [map_smul, P.leftTensor_class k hs, P.rightTensor_class k hs,
        P.cartanMap_projectiveClass k, of_tensor, mul_smul_comm, smul_mul_assoc, and_self]

/-- The image in simple coordinates. The Cartan entry in row `i`, column `j`
is the multiplicity of `Xⱼ` in `Pᵢ`, so this is the transpose Cartan matrix
applied to the regular vector. -/
def regularImage (j : I) : ℝ :=
  ∑ i : I, (P.cartan k i j : ℝ) * P.fpDim k i.rep

/-- Each diagonal Cartan entry is positive. Consequently every coordinate
of the ordinary regular element is positive. -/
theorem regularImage_pos (j : I) : 0 < P.regularImage k j := by
  have pos (i : I) : 0 < P.fpDim k i.rep := by
    rw [P.fpDim_eq_dimensionCharacter k, ← compositionBasis_apply k i]
    exact (B).fpDim_basis_pos (compositionPositiveBasis_isUnital k)
      (compositionPositiveBasis_isTransitive k) i
  have nz : 𝟙 (P.obj j) ≠ 0 := fun h =>
    ((P.isCover j).indecomposable k).1 ((IsZero.iff_id_eq_zero _).mpr h)
  have : Nontrivial (P.obj j ⟶ P.obj j) := ⟨𝟙 _, 0, nz⟩
  have diag : 0 < P.cartan k j j := Module.finrank_pos
  exact Finset.sum_pos' (fun i _ => mul_nonneg (by positivity) (pos i).le)
    ⟨j, Finset.mem_univ _, mul_pos (by exact_mod_cast diag) (pos j)⟩

/-- The Cartan formula agrees with the pushforward of the regular vector,
as tested against every integral linear functional. -/
theorem regularImage_pairing (g : R →ₗ[ℤ] ℤ) :
    (∑ i : I, (g ((B).basis i) : ℝ) * P.regularImage k i) =
      P.regularPairing k (g.comp (cartanMap k)) := by
  simp only [regularImage, Finset.mul_sum]
  rw [Finset.sum_comm, regularPairing]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.comp_apply, P.cartanMap_cover k, P.fpDim_eq_dimensionCharacter k]
  have decomp : g (of (P.obj j)) = ∑ i : I, (P.cartan k j i : ℤ) * g ((B).basis i) := by
    conv_lhs => rw [← (B).basis.sum_repr (of (P.obj j)), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
    exact congrArg (· * g ((B).basis i)) (P.coordinates_eq_multiplicity k _ _)
  rw [decomp, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_natCast]
  ring

/-- EGNO 6.1.11, second assertion. The image in the ordinary Grothendieck
ring is a nonzero regular element, in the real coordinate convention of §3.3. -/
theorem regularImage_isRegularElement : (B).IsRegularElement (P.regularImage k) := by
  constructor
  · obtain ⟨i, _⟩ := compositionPositiveBasis_isUnital (C := C) k
    exact fun h => (P.regularImage_pos k i).ne' (congrFun h i)
  intro z j
  let g := (B).basis.coord j
  obtain ⟨hl, hr⟩ := P.regularPairing_action k z (g.comp (cartanMap k))
  have h : P.regularPairing k (g.comp (cartanMap k)) = P.regularImage k j := by
    rw [← P.regularImage_pairing k]
    simp [g, Module.Basis.coord_apply, Finsupp.single_apply]
  rw [h] at hl hr
  constructor
  · have eq := P.regularImage_pairing k (g.comp (LinearMap.mul ℤ R z))
    simp only [regularPairing, LinearMap.comp_apply, (P.cartanMap_action k z _).1] at hl
    exact eq.trans hl
  · have eq := P.regularImage_pairing k (g.comp ((LinearMap.mul ℤ R).flip z))
    simp only [regularPairing, LinearMap.comp_apply, (P.cartanMap_action k z _).2] at hr
    exact eq.trans hr

/-- Each summand of the category dimension is at least the dimension of
the projective cover of the unit. Indeed, evaluation gives a quotient of
`Xᵢᘁ ⊗ Pᵢ` onto the unit, which lifts to an epimorphism onto the cover. -/
theorem unitCover_fpDim_le (i : I) {Q : C} {p : Q ⟶ 𝟙_ C} (hp : IsProjectiveCover p) :
    P.fpDim k Q ≤ P.fpDim k i.rep * P.fpDim k (P.obj i) := by
  have := RingCategory.simpleUnit (C := C) k
  have := (P.isCover i).epi
  have := (coevaluation_mono_evaluation_epi i.rep (i.repᘁ : C) (id_nonzero _)).2
  let f : (i.repᘁ : C) ⊗ P.obj i ⟶ 𝟙_ C :=
    (tensorLeft (i.repᘁ : C)).map (P.π i) ≫ ε_ i.rep (i.repᘁ : C)
  have seq := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (P.π i))
    (inferInstanceAs (Mono (kernel.ι (P.π i)))) (P.isCover i).epi
  have : Epi ((tensorLeft (i.repᘁ : C)).map (P.π i)) :=
    (tensorLeft_shortExact (i.repᘁ : C) seq).epi_g
  have ep : Epi f := by unfold f; infer_instance
  have := hp.epi
  have := projective_tensor_left (i.repᘁ : C) (P.obj i)
  let g := Projective.factorThru f p
  have : Epi (g ≫ p) := by rw [show g ≫ p = f from Projective.factorThru_comp ..]; exact ep
  have := hp.epi_of_comp k g
  have exactSeq := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact g)
    (inferInstanceAs (Mono (kernel.ι g))) (inferInstanceAs (Epi g))
  have eq : of ((i.repᘁ : C) ⊗ P.obj i) = of (kernel g) + of Q := of_shortExact _ exactSeq
  have d : D (of (i.repᘁ : C)) = D (of i.rep) := GrothendieckRing.fpDim_dual k i.rep
  rw [P.fpDim_eq_dimensionCharacter k, P.fpDim_eq_dimensionCharacter k,
    P.fpDim_eq_dimensionCharacter k, ← d, ← map_mul, ← of_tensor, eq, map_add]
  exact le_add_of_nonneg_left (GrothendieckRing.fpDim_of_nonneg k _)

/-- EGNO 6.1.12. With `N` simple classes, the projective cover of the unit
has Frobenius–Perron dimension at most `FPdim(C) / N`. -/
theorem card_mul_unitCover_fpDim_le {Q : C} {p : Q ⟶ 𝟙_ C} (hp : IsProjectiveCover p) :
    (Fintype.card I : ℝ) * P.fpDim k Q ≤ P.categoryFPDim k := by
  have eft : ft = @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k)) :=
    Subsingleton.elim _ _
  subst ft
  let : Fintype I := @Fintype.ofFinite _ (FiniteAbelianCategory.finite_simples (k := k))
  simpa [categoryFPDim, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => P.unitCover_fpDim_le k i hp)

end SimpleProjectiveCovers

omit ft in
/-- EGNO 6.1.12 with the canonical category dimension and the number of
simple classes, independent of any choice of enumeration or covers. -/
theorem FiniteTensorCategory.card_mul_unitCover_fpDim_le {Q : C} {p : Q ⟶ 𝟙_ C}
    (hp : IsProjectiveCover p) :
    (Nat.card (SimpleClass C) : ℝ) * FiniteTensorCategory.fpDim k Q ≤
      FiniteTensorCategory.globalFPDim k C := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [Nat.card_eq_fintype_card]
  exact (SimpleProjectiveCovers.choose k C).card_mul_unitCover_fpDim_le k hp

end CatLib
