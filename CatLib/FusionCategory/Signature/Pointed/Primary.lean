/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:43:01 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.Splitting
public import CatLib.NumberTheory.FixedIntegers

/-! # Signatures and primary kernel tests for pointed Witt classes -/

@[expose] public section
noncomputable section
namespace CatLib.Signature.Pointed
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false


variable {x y : unitary} {m n p : ℕ}

theorem Presents.pseudo {a : WittGroup ℂ} (h : Presents a n) : a ∈ unitary := by
  obtain ⟨X,e,pt,_⟩ := h
  let := SimpleClass.fintype ℂ X.C
  exact ⟨X,e,IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
    ((integral_of_pointed ℂ pt).isWeaklyIntegral ℂ)⟩

theorem Presents.coprime (h : Presents x.val (m*n)) (c : m.Coprime n) :
    ∃ y z : unitary, Presents y.val m ∧ Presents z.val n ∧ x = y+z := by
  obtain ⟨a,b,r,s,e⟩ := h.split c
  exact ⟨⟨a,r.pseudo⟩,⟨b,s.pseudo⟩,r,s,Subtype.ext e⟩

theorem Presents.signature (h : Presents x.val n) :
    (∀ σ, fp σ x.val = 0) ↔ ∃ d : ℕ, n = d^2 := by
  obtain ⟨X,e,_,dim⟩ := h
  have pos := perron X.C
  rw [dim,Complex.ofReal_natCast] at pos
  have hs (σ : Aut) : fp σ x.val = 0 ↔ sign σ n = 1 := by
    rw [← e,fp_class,dim,Complex.ofReal_natCast]
    exact Iff.rfl
  simp_rw [hs]
  constructor
  · intro s
    have int : IsIntegral ℤ (root n) := by
      apply IsIntegral.of_pow (by decide : 0 < 2)
      rw [pos.sq]
      exact isIntegral_natCast _
    obtain ⟨k,t⟩ := integer_of_fixed_complex int (fun σ => by
      change σ.toRingEquiv (root n) = _
      rw [pos.action,s,map_natCast]
      simp)
    have a : k^2 = (n:ℤ) := by
      have q := pos.sq
      rw [← t] at q
      exact_mod_cast q
    exact ⟨k.natAbs,by rw [← Int.natAbs_pow,a,Int.natAbs_natCast]⟩
  · rintro ⟨d,rfl⟩ σ
    rw [Nat.cast_pow]
    apply Positive.sign_sq
    have dp : 0 < d := Nat.pos_of_ne_zero (fun z => pos.ne (by simp [z]))
    exact fun τ => ⟨d,by positivity,by simp⟩

def phase (x : unitary) : ℂ := scalar (charge x).toMul

theorem phase_add (x y : unitary) : phase (x+y) = phase x * phase y := by
  simp [phase]

theorem ker_iff : x ∈ psi.ker ↔ phase x = 1 ∧ ∀ σ, fp σ x.val = 0 := by
  rw [mem_ker_psi]
  have t : phase x = 1 ↔ charge x = 0 := by
    exact ⟨fun h => Additive.toMul.injective (scalar_injective h),
      fun h => by rw [phase,h]; rfl⟩
  rw [t]

theorem Presents.odd (h : Presents x.val (n^2)) (o : Odd n) : phase x ^ 2 = 1 := by
  obtain ⟨X,e,pt,dim⟩ := h
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨r,hr⟩ := integral_positive (X:=X) (integral_of_pointed ℂ pt)
  rw [phase,charge_eq hr e]
  exact odd_charge (X:=X) pt hr o (dim.trans (Nat.cast_pow ..))

theorem Presents.primary (h : Presents x.val ((p^n)^2)) (hp : p.Prime)
    (c : phase x = 1) : x = 0 := by
  obtain ⟨X,e,pt,dim⟩ := h
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨r,hr⟩ := integral_positive (X:=X) (integral_of_pointed ℂ pt)
  rw [phase,charge_eq hr e] at c
  apply Subtype.ext
  rw [← e]
  exact class_zero_of_prime_power_charge_one (X:=X) (n:=n) hp (by rwa [pow_mul])
    (integral_of_pointed ℂ pt) hr c

/-- At a fixed prime the signatures detect exactly the parity of
the exponent of the dimension. -/
theorem Presents.even_iff (hp : p.Prime) (h : Presents x.val (p^n)) :
    Even n ↔ ∀ σ, fp σ x.val = 0 := by
  rw [h.signature]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨p^j,by rw [pow_add,sq]⟩
  rintro ⟨d,e⟩
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp
    (show d ∣ p^n by rw [e,sq]; exact dvd_mul_right _ _)
  exact ⟨j,Nat.pow_right_injective hp.one_lt (by simpa only [pow_add,sq] using e)⟩

/-- The exponent parity and positive central charge are joint complete
invariants on pointed categories of prime-power dimension. -/
theorem Presents.pow_eq_iff (hp : p.Prime) (h : Presents x.val (p^m))
    (g : Presents y.val (p^n)) : x = y ↔ Even (m+n) ∧ phase x = phase y := by
  have a : Presents (x + -y).val (p^(m+n)) := by rw [pow_add]; exact h.add g.neg
  constructor
  · rintro rfl
    refine ⟨(a.even_iff hp).mpr ?_,rfl⟩
    intro σ
    rw [add_neg_cancel,AddSubgroup.coe_zero,map_zero]
  rintro ⟨⟨j,e⟩,c⟩
  have b : Presents (x + -y).val ((p^j)^2) := by rw [sq,← pow_add,← e]; exact a
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply b.primary hp
  rw [phase_add,c,← phase_add,add_neg_cancel,phase,map_zero]
  rfl

/-- The nonzero primary class of order two and trivial signature is
distinguished by charge −1. -/
def Atom (p : ℕ) (x : unitary) : Prop :=
  p.Prime ∧ (∃ n : ℕ, Presents x.val ((p^n)^2)) ∧ phase x = -1

theorem Atom.cancel (a : Atom p x) (b : Atom p y) : x+y = 0 := by
  obtain ⟨hp,⟨i,h⟩,c⟩ := a
  obtain ⟨_,⟨j,t⟩,d⟩ := b
  have r : Presents (x+y).val ((p^(i+j))^2) := by
    rw [pow_add,mul_pow]
    exact h.add t
  exact r.primary hp (by rw [phase_add,c,d]; norm_num)

theorem Atom.unique (a : Atom p x) (b : Atom p y) : x = y :=
  add_left_cancel ((a.cancel a).trans (a.cancel b).symm)

theorem Atom.order (a : Atom p x) : addOrderOf x = 2 := by
  have ne : x ≠ 0 := fun e => by
    have t := a.2.2
    rw [e,phase,map_zero] at t
    norm_num at t
  exact (addOrderOf_eq_prime_iff.mpr ⟨by rw [two_smul,a.cancel a],ne⟩)

end CatLib.Signature.Pointed
