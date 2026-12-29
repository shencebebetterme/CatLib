/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:26:39 +08:00
-/
module

public import CatLib.Models.WZW.WittGeneration.LevelOne
public import CatLib.FusionCategory.Signature.Pointed.Generation
public import CatLib.FusionCategory.Signature.Pointed.Generators
public import CatLib.NumberTheory.QuadraticPhase.Odd

/-! # Relations of the type A level-one lines in the Witt group

The Gauss phase of the category of prime dimension determines its double
because the latter has square dimension. The dimension-two line is a semion.
At an odd prime the double is zero or the anisotropic norm plane, according
to the residue of the prime modulo four.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Generation
open CategoryTheory FusionCenter Signature.Pointed
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

/-- The class of the type A level-one category with `p` simple objects. -/
def primeLine (p : Nat.Primes) : Signature.unitary :=
  let : NeZero (p.val-1) := ⟨Nat.sub_ne_zero_of_lt p.property.one_lt⟩
  ⟨_,(presents (p.val-1)).pseudo⟩

theorem primeLine_class (p : Nat.Primes) :
    (primeLine p).val = quantumClass (.A (p.val-1)
      (Nat.sub_pos_of_lt p.property.one_lt)) 1 := rfl

theorem primeLine_presents (p : Nat.Primes) : Presents (primeLine p).val p.val := by
  let : NeZero (p.val-1) := ⟨Nat.sub_ne_zero_of_lt p.property.one_lt⟩
  simpa only [Nat.sub_add_cancel p.property.one_lt.le,primeLine_class] using presents (p.val-1)

private theorem levelOne_gauss (n : ℕ) [NeZero n]
    [Fintype (SimpleClass (W (.A n (NeZero.pos n)) 1))] :
    ribbonGaussSum (RibbonCategory.ribbon (C := W (.A n (NeZero.pos n)) 1)) =
      ∑ i : ZMod (n+1), scalarA (n+1) i.val := by
  let t := DynkinType.A n (NeZero.pos n)
  rw [ribbonGaussSum,← Equiv.sum_comp (quantumModel t 1).labels,
    ← Equiv.sum_comp (ALevelOne.degree n)]
  apply Finset.sum_congr rfl
  intro a _
  have d : ribbonSimpleDimension (RibbonCategory.ribbon (C := W t 1))
      ((quantumModel t 1).labels a) = (a.qdim : ℂ) := quantumModel_qdim t 1 a
  rw [d,Model.twistScalar_eq,dimension n a,twist n a]
  simp

theorem quantum_phase (t : DynkinType) (k : ℕ)
    [Fintype (SimpleClass (W t k))] {x : Signature.unitary} (h : quantumClass t k = x.val) :
    phase x = multiplicativeCentralCharge (RibbonCategory.ribbon (C := W t k)) :=
  Signature.charge_eq (X := Witt.ofCategory ℂ (W t k) (quantumModel t k).nondegenerate)
    (x := x) (r := RibbonCategory.ribbon (C := W t k)) (quantumModel_positive t k) h

private theorem levelOne_phase (n : ℕ) [NeZero n] {x : Signature.unitary}
    (h : quantumClass (.A n (NeZero.pos n)) 1 = x.val) :
    phase x = Signature.phase (∑ i : ZMod (n+1), scalarA (n+1) i.val) := by
  let t := DynkinType.A n (NeZero.pos n)
  let := SimpleClass.fintype ℂ (W t 1)
  exact (quantum_phase t 1 h).trans (congrArg Signature.phase (levelOne_gauss n))

theorem line_phase (p : Nat.Primes) [NeZero p.val] :
    phase (primeLine p) = Signature.phase (∑ i : ZMod p.val, scalarA p.val i.val) := by
  let : NeZero (p.val-1) := ⟨Nat.sub_ne_zero_of_lt p.property.one_lt⟩
  have e := levelOne_phase (p.val-1) (x := primeLine p) rfl
  have same (m n : ℕ) [NeZero m] [NeZero n] (eq : m = n) :
      (∑ i : ZMod m, scalarA m i.val) = ∑ i : ZMod n, scalarA n i.val := by
    subst n
    rfl
  exact e.trans (congrArg Signature.phase (same _ _ (Nat.sub_add_cancel p.property.one_lt.le)))

private theorem phase_sq (p : Nat.Primes) [NeZero p.val] {a : ℂ}
    (e : (∑ i : ZMod p.val, scalarA p.val i.val) =
      a * conj (∑ i : ZMod p.val, scalarA p.val i.val)) : phase (primeLine p) ^ 2 = a := by
  let z := ∑ i : ZMod p.val, scalarA p.val i.val
  have nz : z ≠ 0 := by
    intro h
    have t := line_phase p
    change phase _ = Signature.phase z at t
    rw [h,Signature.phase,zero_div] at t
    exact Signature.scalar_ne _ t
  change z = a * conj z at e
  rw [line_phase,Signature.phase,div_pow]
  change z^2 / (‖z‖:ℂ)^2 = a
  rw [div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))),
    ← Complex.ofReal_pow,Complex.sq_norm,← Complex.mul_conj]
  linear_combination z * e

/-- Express the level-one twist by the quadratic form on its generating line. -/
theorem scalarA_quadratic {n : ℕ} [NeZero n] (j : ℕ) :
    scalarA n j = Complex.exp (Real.pi * Complex.I * (n-1) * (j:ℂ)^2 / n) := by
  rw [scalarA,Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨k,hk⟩ := Int.even_mul_pred_self j
  refine ⟨-k,?_⟩
  have hp : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hi : (j : ℂ) * (j-1) = k + k := by exact_mod_cast hk
  rw [Int.cast_neg]
  field_simp
  linear_combination (-n : ℂ)*hi

private theorem scalarA_odd {p : ℕ} [NeZero p] (h : Odd p) (i : ZMod p) :
    scalarA p i.val = ZMod.stdAddChar ((↑(p/2 : ℕ) : ZMod p) * i^2) := by
  have e : (↑(p/2 : ℕ) : ZMod p) * i^2 = ((↑(p/2 : ℕ) * (i.val : ℤ)^2 : ℤ) : ZMod p) := by
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_pow,ZMod.natCast_zmod_val]
  have ht : (↑(p/2 : ℕ) : ℂ) * 2 + 1 = p := by
    exact_mod_cast (show p/2*2+1 = p by have := Nat.odd_iff.mp h; omega)
  rw [scalarA_quadratic,e,ZMod.stdAddChar_coe]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,← ht]
  congr 1
  ring

/-- The squared phase is determined by the parity of the half-prime. -/
theorem primeLine_phase_sq (p : Nat.Primes) (ne : p.val ≠ 2) :
    phase (primeLine p) ^ 2 = (-1:ℂ)^(p.val/2) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  have h := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left ne)
  have a : (↑(p.val/2 : ℕ) : ZMod p.val) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    have := p.property.one_lt
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply phase_sq
  simp_rw [scalarA_odd h]
  exact QuadraticPhase.odd_phase h (AddChar.IsPrimitive.of_ne_one
    (ZMod.isPrimitive_stdAddChar _ a))

/-- The semion phase squares to the fourth power of the Ising phase. -/
theorem semion_phase_sq :
    phase (primeLine ⟨2,Nat.prime_two⟩) ^ 2 = Ising.ζ ^ 4 := by
  have e : scalarA 2 1 = Ising.ζ ^ 4 := by
    rw [scalarA,Ising.ζ,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have f : scalarA 2 0 = 1 := by simp [scalarA]
  have h : ∑ i : ZMod 2, scalarA 2 i.val = 1 + Ising.ζ^4 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv 2).toEquiv,Fin.sum_univ_two]
    exact congrArg₂ (· + ·) f e
  apply phase_sq
  change (∑ i : ZMod 2, scalarA 2 i.val) = Ising.ζ^4 * conj (∑ i : ZMod 2, scalarA 2 i.val)
  rw [h,map_add,map_one,mul_add,mul_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.norm_eq_one_of_pow_eq_one (show (Ising.ζ^4)^4 = 1 by
      rw [← pow_mul]; exact Ising.ζ_pow_sixteen) (by decide),one_pow,Complex.ofReal_one,add_comm]

/-- Two semion factors represent the class of four Ising factors. -/
theorem semion_double :
    2 • (primeLine ⟨2,Nat.prime_two⟩).val = 4 • Witt.classOf Ising.model := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have e : 2 • primeLine p = 2 • Signature.isingSquare := by
    apply match_square (m := 1) (n := 2) Nat.prime_two
    · exact (primeLine_presents p).nsmul 2
    · exact Signature.square_presents.nsmul 2
    rw [phase_smul,phase_smul,Signature.phase_isingSquare,← pow_mul]
    exact semion_phase_sq
  exact (congrArg Subtype.val e).trans (mul_smul 2 2 _).symm

/-- The order-`p` metric line is self-inverse for `p ≡ 1 (mod 4)`. -/
theorem primeLine_double_one (p : Nat.Primes) (h : p.val % 4 = 1) :
    2 • (primeLine p).val = 0 := by
  have eq : 2 • primeLine p = 0 := by
    apply Presents.primary (p := p.val) (n := 1) _ p.property
    · rw [phase_smul,primeLine_phase_sq p (by omega)]
      exact (show Even (p.val / 2) by rw [Nat.even_iff]; omega).neg_one_pow
    · rw [pow_one]
      exact (primeLine_presents p).nsmul 2
  exact congrArg Subtype.val eq

/-- At a prime `p ≡ 3 (mod 4)`, two copies of the line give the norm plane. -/
theorem primeLine_double_three (p : Nat.Primes) (h : p.val % 4 = 3) :
    2 • (primeLine p).val = (primary p).val := by
  have a : Atom p.val (2 • primeLine p) := by
    refine ⟨p.property,⟨1,by rw [pow_one]; exact (primeLine_presents p).nsmul 2⟩,?_⟩
    rw [phase_smul,primeLine_phase_sq p (by omega)]
    exact (show Odd (p.val / 2) by rw [Nat.odd_iff]; omega).neg_one_pow
  exact congrArg Subtype.val (a.unique (atom p))

end CatLib.WZW.Generation
