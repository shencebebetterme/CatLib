/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Exterior
public import CatLib.TensorCategory.Equivariantization.FPDim
public import CatLib.NumberTheory.WittTrace
public import CatLib.TensorCategory.Classification

/-! # The scale-five idempotent of the exceptional ring

The integral virtual object corresponding to the last one-dimensional
character has square five times itself. Its negative coefficient can
be cleared modulo any positive integer by adding copies of simple 6.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

open GrothendieckRing CategoryTheory.Limits
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (e : Fin 7 ≃ SimpleClass C) (rules : categoryTable ℂ e = HeckeCenter.Exceptional.based)

def lam : Fin 7 → ℤ := ![1,0,0,1,1,1,-1]

def virtualObj : GrothendieckRing C := ∑ i, lam i • of (e i).rep

include rules in
theorem virtual_square : virtualObj e * virtualObj e = (5 : ℕ) • virtualObj e := by
  have fact : ∀ k, ∑ i, ∑ j, lam i * lam j *
      (HeckeCenter.Exceptional.based i j k : ℤ) = 5 * lam k := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    decide +kernel
  simp only [virtualObj,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    categoryTable_grothendieck_mul ℂ e,rules,Finset.smul_sum,smul_smul,← mul_assoc]
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← Finset.sum_smul]
  rw [Finset.sum_comm]
  have h : ∑ i, ∑ j, lam j * lam i * (HeckeCenter.Exceptional.based i j k : ℤ) =
      5 * lam k := by
    rw [← fact]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (lam j)]
  rw [h,mul_smul]
  simp

omit [Fintype (SimpleClass C)] in
theorem virtual_lift (a : ℕ) (ha : 0 < a) : ∃ X : C,
    of X = virtualObj e + a • of (e 6).rep := by
  let V := fun i : Fin 7 => fun _ : Fin ((lam i + if i = 6 then (a : ℤ) else 0).toNat) =>
    (e i).rep
  refine ⟨⨁ fun i => ⨁ V i,?_⟩
  simp only [of_biproduct,V,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  have eq (i : Fin 7) : ((lam i + if i = 6 then (a : ℤ) else 0).toNat : ℤ) =
      lam i + if i = 6 then (a : ℤ) else 0 := by
    apply Int.toNat_of_nonneg
    fin_cases i <;> norm_num [lam]
    omega
  simp only [← natCast_zsmul,eq,add_smul,ite_smul,Finset.sum_add_distrib,
    virtualObj,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [Fintype (SimpleClass C)] in
private theorem tensor_pow (X : C) (n : ℕ) : of (tensorPowerObject X n) = (of X)^n := by
  induction n with
  | zero => rw [tensorPowerObject,of_unit,pow_zero]
  | succ n ih => rw [tensorPowerObject,of_tensor,ih,pow_succ']

private theorem pow_lift {A : Type*} [Ring A] (x y : A) (a : ℕ)
    (sq : x * x = (5 : ℕ) • x) (b : ℕ) (hb : 0 < b) :
    ∃ z : A, (x + a • y) ^ b = (5^(b-1) : ℕ) • x + a • z := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : b = 0
    · subst b
      exact ⟨y, by simp⟩
    obtain ⟨z,e⟩ := ih (Nat.pos_of_ne_zero h)
    refine ⟨(5^(b-1) : ℕ) • (x*y) + z * (x + a • y),?_⟩
    rw [pow_succ,e,add_mul,smul_mul_assoc,smul_mul_assoc,mul_add,sq,mul_smul_comm,smul_add,
      smul_smul,smul_comm (5^(b-1) : ℕ) a,smul_add,add_assoc]
    rw [← pow_succ,Nat.sub_add_cancel (Nat.pos_of_ne_zero h),Nat.add_sub_cancel]

include rules in
theorem approximants (a : ℕ) (ha : 0 < a) : ∃ X : C, ∀ b : ℕ, 0 < b →
    ∃ z : GrothendieckRing C,
      of (tensorPowerObject X b) = (5^(b-1) : ℕ) • virtualObj e + a • z := by
  obtain ⟨X,hX⟩ := virtual_lift e a ha
  refine ⟨X,fun b hb => ?_⟩
  rw [tensor_pow,hX]
  exact pow_lift _ _ _ (virtual_square e rules) b hb

def functional (f : Fin 7 → ℂ) : GrothendieckRing C →ₗ[ℤ] ℂ :=
  (simpleBasis ℂ).constr ℤ (fun i => f (e.symm i))

theorem functional_simple (f : Fin 7 → ℂ) (i : Fin 7) :
    functional e f (of (e i).rep) = f i := by
  rw [← simpleBasis_apply ℂ,functional,Module.Basis.constr_basis,e.symm_apply_apply]

theorem functional_object (f : Fin 7 → ℂ) (X : C) :
    functional e f (of X) = ∑ i, (Module.finrank ℂ ((e i).rep ⟶ X) : ℂ) * f i := by
  rw [GrothendieckRing.of_eq_sum_simples ℂ,← e.sum_comp]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,functional_simple,zsmul_eq_mul,Int.cast_natCast]

theorem functional_int (f : Fin 7 → ℂ) (h : ∀ i, IsIntegral ℤ (f i)) (x : GrothendieckRing C) :
    IsIntegral ℤ (functional e f x) := by
  rw [← (simpleBasis ℂ).sum_repr x,← e.sum_comp,map_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  rw [simpleBasis_apply,map_zsmul,functional_simple,zsmul_eq_mul]
  exact (isIntegral_intCast _).mul (h _)


/-- Integer-valuedness here means integrality over the rational integers. -/
def sumFun (f : ℕ → Fin 7 → ℂ) (n : ℕ) : ℂ :=
  ∑ j, (lam j : ℂ) * f n j

theorem functional_lambda (f : ℕ → Fin 7 → ℂ) (n : ℕ) :
    functional e (f n) (virtualObj e) = sumFun f n := by
  simp only [virtualObj,sumFun,map_sum,map_zsmul,functional_simple]
  exact Finset.sum_congr rfl fun _ _ => zsmul_eq_mul _ _

/-- Grouping the rotation on an invariant space into blocks gives
a family of simultaneous integral power sums. -/
def RotationTraces (f : ℕ → Fin 7 → ℂ) : Prop :=
  ∀ (m a : ℕ), 0 < m → 0 < a → ∀ X : C, ∃ t : ℕ, ∃ z : Fin t → ℂ,
    (∀ j, IsIntegral ℤ (z j)) ∧ ∀ b c : ℕ, b * c = a →
    ∑ j, z j ^ b = ∑ l, (Module.finrank ℂ ((e l).rep ⟶ tensorPowerObject X b) : ℂ) * f (m*c) l

omit [Fintype (SimpleClass C)] in
theorem RotationTraces.integral {f : ℕ → Fin 7 → ℂ} (tr : RotationTraces e f)
    (m : ℕ) (hm : 0 < m) (j : Fin 7) : IsIntegral ℤ (f m j) := by
  obtain ⟨t,z,iz,hz⟩ := tr m 1 hm Nat.one_pos (e j).rep
  have h := hz 1 1 rfl
  have obj (i : Fin 7) : Module.finrank ℂ ((e i).rep ⟶ tensorPowerObject (e j).rep 1) =
      if i = j then 1 else 0 := by
    rw [tensorPowerObject,tensorPowerObject,(Linear.homCongr ℂ (Iso.refl _) (ρ_ _)).finrank_eq,
      simpleClass_hom_finrank,e.injective.eq_iff]
    by_cases hi : i = j <;> simp [hi]
  simp [obj,ite_mul] at h
  rw [← h]
  exact IsIntegral.sum _ (fun i _ => iz i)

include rules in
theorem interpolate {f : ℕ → Fin 7 → ℂ} (tr : RotationTraces e f)
    (p : ℕ) (hp : p.Prime) : WittTrace.Interpolation (sumFun f) 5 p := by
  intro m n hm
  have hn := pow_pos hp.pos n
  obtain ⟨X,lift⟩ := approximants e rules _ hn
  obtain ⟨t,z,iz,hz⟩ := tr m _ hm hn X
  refine ⟨t,z,iz,fun i hi => ?_⟩
  let b := p^i
  let c := p^(n-i)
  have hb : 0 < b := pow_pos hp.pos _
  have hc : 0 < c := pow_pos hp.pos _
  have eq : b*c = p^n := by rw [show b*c = p^i * p^(n-i) from rfl,← pow_add,Nat.add_sub_of_le hi]
  obtain ⟨y,hy⟩ := lift b hb
  rw [hz b c eq,← functional_object,hy,map_add,map_nsmul,map_nsmul,functional_lambda,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_pow,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero))]
  exact functional_int e _ (tr.integral e _ (mul_pos hm hc)) _

include rules in
theorem descent {f : ℕ → Fin 7 → ℂ} (tr : RotationTraces e f)
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (cop : k.Coprime 5)
    (h : ∀ t : ℕ, 0 < t → sumFun f (m*k*t) = 0) : sumFun f m = 0 := by
  apply WittTrace.descend (d := 5) _ (fun p hp _ => interpolate e rules tr p hp) m k hm hk cop h
  intro n hn
  exact IsIntegral.sum _ fun i _ => (isIntegral_intCast _).mul (tr.integral e n hn i)

end Palcoux
end CatLib.MoritaClassification
