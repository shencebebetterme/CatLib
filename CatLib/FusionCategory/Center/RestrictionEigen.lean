/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:11:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Center.PositiveCharacter
public import CatLib.FusionCategory.Finiteness.GrothendieckMaps
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Central restriction and the eigenvalues of the induced unit

The action of the restricted induced unit on the restricted central classes
is the induction Gram matrix. Its eigenvectors from the normalized S matrix
span the unit in every algebra receiving the Grothendieck ring. A column
with nonzero unit multiplicity yields a nonzero eigenvector in the
complexified ring, detected by the coefficient of the tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory
open scoped Classical ComplexConjugate TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000
attribute [local instance] centerRigid fusionCategory_center

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Center C))]
local notation "L" => SimpleClass (Center C)
local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := Center C) ℂ
local notation "K" => GrothendieckRing C

/-- The class of the restricted induced unit. -/
def averageUnit : K := GrothendieckRing.of (centralInductionObj (C := C) ℂ (𝟙_ C)).1

theorem averageUnit_mul (b : L) :
    GrothendieckRing.of b.rep.1 * averageUnit =
      ∑ c : L, ((∑ i : I, coeff b i * coeff c i : ℕ) : ℤ) • GrothendieckRing.of c.rep.1 := by
  let := FusionCategory.center ℂ C
  let A := centralInductionObj ℂ b.rep.1
  let e : A ≅ b.rep ⊗ centralInductionObj ℂ (𝟙_ C) :=
    (inductionAdjunction (C := C) ℂ).1.mapIso (ρ_ b.rep.1).symm ≪≫
      centralInduction_projection ℂ b.rep (𝟙_ C)
  have q : GrothendieckRing.of b.rep.1 * averageUnit =
      ModularDimension.forgetRingHom (GrothendieckRing.of A) := by
    rw [ModularDimension.forgetRingHom_of,averageUnit,← GrothendieckRing.of_tensor]
    exact GrothendieckRing.of_iso ((Center.forget C).mapIso e.symm)
  rw [q,GrothendieckRing.of_eq_sum_simples ℂ A,map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_zsmul,ModularDimension.forgetRingHom_of,gram]
  have adj := (adjointHomLinearEquiv ℂ (inductionAdjunction (C := C) ℂ).2 c.rep b.rep.1).finrank_eq
  exact congrArg (fun n : ℕ => (n : ℤ) • GrothendieckRing.of c.rep.1) adj

variable (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "S" => centerNormalizedS p r

omit [Fintype (SimpleClass (Center C))] in
theorem vacuum_entry_ne (k : L) (hs : p.IsSpherical) : S u k ≠ 0 := by
  simp only [vacuum_entry,ribbonTrace_id_eq_ribbonSimpleDimension]
  exact div_ne_zero (ribbonSimpleDimension_ne_zero r k) (sphericalGlobalDimension_ne_zero p hs)

/-- The eigenvalue on an S column. -/
def quotient (k : L) := (vacuum k : ℂ) / S u k

variable {A : Type*} [Ring A] [Algebra ℂ A] (χ : GrothendieckRing C →+* A)

def eigen (k : L) : A := ∑ b : L, S b k • χ (GrothendieckRing.of b.rep.1)

include hs ht in
theorem eigen_span :
    ∑ k : L, conj (S u k) • eigen p r χ k = 1 := by
  have orth (b : L) : ∑ k : L, conj (S u k) * S b k = if u = b then 1 else 0 := by
    have eq := congrArg (fun M : Matrix L L ℂ => M b u)
      (mul_eq_one_comm.mp (centerNormalizedS_unitary p hs r ht))
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.one_apply, eq_comm (a := u), mul_comm] using eq
  simp only [eigen, Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,orth]
  have t : GrothendieckRing.of (u).rep.1 = 1 :=
    (GrothendieckRing.of_iso ((Center.forget C).mapIso (fusionUnitClassRepIso ℂ))).trans
      GrothendieckRing.of_unit
  simp [ite_smul,t]

include hs ht in
theorem eigen_mul (k : L) :
    eigen p r χ k * χ averageUnit = quotient p r k • eigen p r χ k := by
  have orth (l : L) : ∑ b : L, conj (S b l) * S b k = if l = k then 1 else 0 := by
    have eq := congrArg (fun M : Matrix L L ℂ => M l k) (centerNormalizedS_unitary p hs r ht)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,Matrix.one_apply] using eq
  have step (c : L) :
      ∑ b : L, S b k * ((∑ i : I, coeff b i * coeff c i : ℕ) : ℂ) =
      quotient p r k * S c k := by
    simp only [Nat.cast_sum,Nat.cast_mul,spectrum p hs r ht,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ l : L, (∑ b : L, conj (S b l) * S b k) * (quotient p r l * S c l) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by unfold quotient; ring
      _ = _ := by simp [orth,ite_mul]
  unfold eigen
  rw [Finset.sum_mul]
  simp only [smul_mul_assoc,← map_mul,averageUnit_mul,map_sum,map_zsmul,
    Finset.smul_sum,← Int.cast_smul_eq_zsmul ℂ,Int.cast_natCast,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,step]

omit hs ht in
theorem mul_eigen (k : L) :
    χ averageUnit * eigen p r χ k = eigen p r χ k * χ averageUnit := by
  unfold eigen
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_smul_comm,smul_mul_assoc,← map_mul,← map_mul]
  congr 2
  unfold averageUnit
  rw [← GrothendieckRing.of_tensor,← GrothendieckRing.of_tensor]
  exact GrothendieckRing.of_iso (b.rep.2.β _).symm

local notation "G" => ℂ ⊗[ℤ] GrothendieckRing C
def complexify : K →+* G := Algebra.TensorProduct.includeRight.toRingHom

omit [Fintype (SimpleClass (Center C))] in
theorem complexify_unit (X : C) :
    ((simpleBasis ℂ).baseChange ℂ).repr (complexify (GrothendieckRing.of X)) (fusionUnitClass ℂ) =
      Module.finrank ℂ ((fusionUnitClass (C := C) ℂ).rep ⟶ X) := by
  let B := (simpleBasis (C := C) ℂ).baseChange ℂ
  have e (i : I) : complexify (GrothendieckRing.of i.rep) = B i := by
    rw [show B i = _ from Module.Basis.baseChange_apply _ _ _,simpleBasis_apply]
    rfl
  rw [GrothendieckRing.of_eq_sum_simples ℂ X]
  change B.repr _ _ = _
  simp only [map_sum,map_zsmul,e,Module.Basis.repr_self,Finsupp.finsetSum_apply,
    Finsupp.smul_apply,Finsupp.single_apply]
  simp

include hs ht in
theorem eigen_ne (k : L) (hk : vacuum k ≠ 0) : eigen p r complexify k ≠ 0 := by
  intro h
  have q := congrArg (fun x => ((simpleBasis ℂ).baseChange ℂ).repr x
    (fusionUnitClass (C := C) ℂ)) h
  have symm (b : L) : S b k = S k b := congrArg (· / _) (r.sMatrix_comm ℂ b k)
  simp only [eigen,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    complexify_unit,smul_eq_mul,map_zero,Finsupp.zero_apply,symm] at q
  exact hk (Nat.cast_eq_zero (R := ℂ) |>.mp ((s_fixed p hs r ht k).symm.trans q))

section Transport
variable {E : Type*} [Category* E] [FusionCategory ℂ E] [Fintype (SimpleClass E)]
    [Fintype (SimpleClass (Center E))]
    (q : PivotalStructure E) (hq : q.IsSpherical) (t : RibbonStructure (Center E))
    (ht' : CenterTwistInducedBy q t.toBraidingTwist)
    (F : GrothendieckRing C →+* GrothendieckRing E)
    (n : ℕ) (scale : averageUnit (C := E) = n • F averageUnit)

include hs ht hq ht' scale in
/-- If central averaging scales by n under a ring map, every constituent
of the target induced unit has its eigenvalue among the scaled source
eigenvalues. No faithfulness or surjectivity of the ring map is needed. -/
theorem quotient_transport (k : SimpleClass (Center E)) (hk : vacuum k ≠ 0) :
    ∃ l : L, vacuum l ≠ 0 ∧
      (vacuum k : ℂ) * S u l =
        n * (vacuum l : ℂ) * centerNormalizedS q t (fusionUnitClass ℂ) k := by
  let ψ := complexify.comp F
  let V := eigen q t complexify k
  let W := eigen p r ψ
  have nz : V ≠ 0 := eigen_ne q hq t ht' k hk
  obtain ⟨l,nl⟩ : ∃ l, W l * V ≠ 0 := by
    by_contra! z
    apply nz
    rw [← one_mul V, ← eigen_span p hs r ht ψ, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => by rw [smul_mul_assoc,z,smul_zero]
  have step : ((n : ℂ) * quotient p r l) • (W l * V) = quotient q t k • (W l * V) := by
    calc
      _ = (W l * complexify (averageUnit (C := E))) * V := by
        rw [scale,map_nsmul,← Nat.cast_smul_eq_nsmul ℂ,mul_smul_comm,smul_mul_assoc]
        change _ = (n : ℂ) • (W l * ψ averageUnit * V)
        rw [show W l * ψ averageUnit = quotient p r l • W l from eigen_mul p hs r ht ψ l,
          smul_mul_assoc,smul_smul]
      _ = _ := by
        rw [mul_assoc,show complexify averageUnit * V = quotient q t k • V from
          (mul_eigen q t complexify k).trans (eigen_mul q hq t ht' complexify k),mul_smul_comm]
  have eq := smul_left_injective ℂ nl step
  unfold quotient at eq
  rw [← mul_div_assoc,div_eq_div_iff (vacuum_entry_ne p r l hs) (vacuum_entry_ne q t k hq)] at eq
  refine ⟨l,fun hl => ?_,eq.symm⟩
  rw [hl,Nat.cast_zero,mul_zero,zero_mul] at eq
  exact mul_ne_zero (show (vacuum k : ℂ) ≠ 0 by exact_mod_cast hk)
    (vacuum_entry_ne p r l hs) eq.symm

end Transport
end CatLib.FusionCenter.Restriction
