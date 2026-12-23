/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:21:49 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.EighthCharge
public import CatLib.FusionCategory.Signature.Pointed.Kernel
public import CatLib.FusionCategory.Signature.PointedIsing

/-! # Sufficient generators for the pointed Witt subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Signature.Pointed
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter Witt Fermionic
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

variable {x y : unitary} {p m n : ℕ}

theorem Presents.smul (h : Presents x.val m) (a : ℕ) :
    Presents (a • x).val (m^a) := by
  induction a with
  | zero => simpa using presents_zero
  | succ a ih =>
    rw [succ_nsmul,pow_succ]
    exact ih.add h

theorem phase_smul (a : ℕ) (x : unitary) : phase (a • x) = phase x ^ a := by
  induction a with
  | zero => rw [zero_smul,pow_zero,phase,map_zero]; rfl
  | succ a ih => rw [succ_nsmul,phase_add,ih,pow_succ]

theorem match_square (hp : p.Prime) (h : Presents x.val ((p^m)^2))
    (g : Presents y.val ((p^n)^2)) (e : phase x = phase y) : x = y := by
  have a : Presents (x + -y).val ((p^(m+n))^2) := by rw [pow_add,mul_pow]; exact h.add g.neg
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  apply a.primary hp
  rw [phase_add,e,← phase_add,add_neg_cancel,phase,map_zero]
  rfl

/-- Even powers of the Ising class account for pointed square orders
supported at two. -/
theorem two_square (h : Presents x.val ((2^n)^2)) :
    ∃ a : ℕ, x.val = a • (classOf Ising.model) := by
  obtain ⟨X,f,e⟩ := representatives 14
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨r,p,z⟩ := f.ribbon
  have v : Ising.ζ ^ 14 = (Ising.ζ ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact Ising.ζ_pow_sixteen)
  have pt := ModularHeight.pointed_of_negative_eighth (X:=X) p (z.trans v) f.dim
  have b : Presents (classOf X) 4 := ⟨X,rfl,pt,by simpa using f.dim⟩
  let y : unitary := ⟨_,b.pseudo⟩
  have c : phase y = Ising.ζ ^ 14 := (charge_eq (x:=y) p rfl).trans z
  have t : IsPrimitiveRoot (phase y) 8 := by
    rw [c]
    exact Ising.ζ_primitive.pow_div_gcd 14 (by decide)
  obtain ⟨a,_,eq⟩ := t.eq_pow_of_pow_eq_one h.eighth
  have u : Presents (a • y).val ((2^a)^2) := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact Presents.smul (x:=y) b a
  have w := match_square Nat.prime_two h u (eq.symm.trans (phase_smul a y).symm)
  refine ⟨a*14,?_⟩
  rw [w,mul_smul,← e]
  rfl

variable (S : AddSubgroup (WittGroup ℂ))

theorem primary_mem (hp : p.Prime)
    (line : ∃ y, Presents y p ∧ y ∈ S)
    (spin : classOf Ising.model ∈ S)
    (plane : p ≠ 2 → ∃ y, Presents y (p^2) ∧ y ∈ S ∧ y ≠ 0)
    {a : WittGroup ℂ} (h : Presents a (p^n)) : a ∈ S := by
  have sqr {b : WittGroup ℂ} {i : ℕ} (hb : Presents b ((p^i)^2)) : b ∈ S := by
    let v : unitary := ⟨b,hb.pseudo⟩
    by_cases e : p = 2
    · subst p
      obtain ⟨k,u⟩ := two_square (x:=v) hb
      rw [show b = _ from u]
      exact S.nsmul_mem spin k
    obtain ⟨c,g,m,ne⟩ := plane e
    let w : unitary := ⟨c,g.pseudo⟩
    have o : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left e)
    have t : Atom p w := by
      have u : Presents w.val ((p^1)^2) := by rw [pow_one]; exact g
      exact (primary_alternative u hp (Presents.odd (x:=w) g o)).resolve_left
        (fun k => ne (congrArg Subtype.val k))
    rcases primary_alternative (x:=v) hb hp (Presents.odd (x:=v) hb o.pow) with z|r
    · exact (show b = 0 from congrArg Subtype.val z).symm ▸ S.zero_mem
    exact (show b = c from congrArg Subtype.val (r.unique t)).symm ▸ m
  rcases Nat.even_or_odd n with ⟨j,rfl⟩|⟨j,rfl⟩
  · apply sqr (i:=j)
    rwa [← pow_mul,mul_two]
  obtain ⟨y,u,t⟩ := line
  have m : a+y ∈ S := by
    apply sqr (i:=j+1)
    rw [← pow_mul,show (j+1)*2 = 2*j+1+1 by omega,pow_succ]
    exact h.add u
  simpa using S.sub_mem m t

end CatLib.Signature.Pointed
