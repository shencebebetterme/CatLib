/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:51:14 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.Planes
public import CatLib.FusionCategory.Signature.PointedIsing

/-! # The prime generators of the pointed higher charge kernel -/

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


variable {x : unitary} {m n : ℕ}

/-- Coprime orders of pointed representatives force a class to vanish. -/
theorem Presents.disjoint (a : Presents x.val m) (b : Presents x.val n)
    (cop : m.Coprime n) : x = 0 := by
  obtain ⟨X,e,p,d⟩ := a
  obtain ⟨Y,f,q,c⟩ := b
  obtain ⟨U,r,u,i⟩ := exists_anisotropic_reduction X
  obtain ⟨V,s,v,j⟩ := exists_anisotropic_reduction Y
  obtain ⟨E⟩ := anisotropic_unique (i.symm.trans (e.trans (f.symm.trans j))) u v
  let := SimpleClass.fintype ℂ X.C
  let := SimpleClass.fintype ℂ Y.C
  let := SimpleClass.fintype ℂ U.C
  have ip := integral_of_pointed ℂ p
  obtain ⟨t,_,g⟩ := (r.integral ip).globalFPDim_nat
  obtain ⟨k,h⟩ := r.dimension_factor ip
  obtain ⟨l,z⟩ := s.dimension_factor (integral_of_pointed ℂ q)
  rw [d,g] at h
  rw [c,← fusionGlobalFPDim_equivalence ℂ E.equiv,g] at z
  have one : t = 1 := Nat.eq_one_of_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd
    (show t ∣ m from ⟨k^2,by exact_mod_cast h⟩) (show t ∣ n from ⟨l^2,by exact_mod_cast z⟩))
  rw [one,Nat.cast_one] at g
  exact Subtype.ext (e.symm.trans (i.trans (zero_of_units U
    ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits ℂ).mp g))))

def primary (p : Nat.Primes) : unitary := (plane p p.property).choose

theorem primary_spec (p : Nat.Primes) :
    Presents (primary p).val (p.val^2) ∧ phase (primary p) = -1 :=
  (plane p p.property).choose_spec

theorem atom (p : Nat.Primes) : Atom p (primary p) :=
  ⟨p.property,⟨1,by rw [pow_one]; exact (primary_spec p).1⟩,(primary_spec p).2⟩

theorem primary_inj : Function.Injective primary := by
  intro p q e
  by_contra ne
  have cop := (Nat.coprime_primes p.property q.property).mpr (show p.val ≠ q.val from
    fun t => ne (Subtype.ext t))
  have t := (primary_spec q).1
  rw [← e] at t
  have ez := (primary_spec p).1.disjoint t ((cop.pow_left 2).pow_right 2)
  have o := (atom p).order
  rw [ez,addOrderOf_zero] at o
  contradiction

theorem primary_characterization (p : Nat.Primes) (h : Presents x.val (p.val^n)) :
    x = primary p ↔ addOrderOf x = 2 ∧ ∀ σ, fp σ x.val = 0 := by
  constructor
  · rintro rfl
    exact ⟨(atom p).order,(atom p).trivial_signature⟩
  rintro ⟨o,s⟩
  obtain ⟨d,e⟩ := h.signature.mp s
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow p.property).mp
    (show d ∣ p.val^n by rw [e,sq]; exact dvd_mul_right _ _)
  rw [e] at h
  have c : phase x ^ 2 = 1 := by
    have a := addOrderOf_nsmul_eq_zero x
    rw [o,two_smul] at a
    rw [sq,← phase_add,a,phase,map_zero]
    rfl
  rcases primary_alternative h p.property c with rfl|a
  · rw [addOrderOf_zero] at o; contradiction
  exact a.unique (atom p)

open Fermionic
local notation "J" => classOf Ising.model

theorem primary_two : (primary ⟨2,Nat.prime_two⟩).val = 8 • (J) := by
  obtain ⟨X,f,e⟩ := representatives 14
  let := SimpleClass.fintype ℂ X.C
  obtain ⟨r,p,z⟩ := f.ribbon
  have v : Ising.ζ ^ 14 = (Ising.ζ ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_add]; exact Ising.ζ_pow_sixteen)
  have pt := ModularHeight.pointed_of_negative_eighth (X:=X) p (z.trans v) f.dim
  have a : Presents (classOf X) 4 := ⟨X,rfl,pt,by simpa using f.dim⟩
  have b := a.add a
  let y : unitary := ⟨_,(b.add b).pseudo⟩
  have eq : y.val = 8 • (J) := by
    change classOf X + classOf X + (classOf X + classOf X) = _
    rw [e,← add_smul,← add_smul]
    change 56 • (J) = _
    rw [show 56 = 3*16+8 from rfl,add_smul,mul_smul,period,smul_zero,zero_add]
  have c : phase y = -1 := by
    obtain ⟨U,g,w⟩ := representatives 8
    let := SimpleClass.fintype ℂ U.C
    obtain ⟨s,t,u⟩ := g.ribbon
    rw [phase,charge_eq t (w.trans eq.symm),u,Ising.ζ_pow_eight]
  have ay : Atom 2 y := ⟨Nat.prime_two,⟨4,b.add b⟩,c⟩
  exact (congrArg Subtype.val ((atom ⟨2,Nat.prime_two⟩).unique ay)).trans eq

theorem primary_kernel :
    psi.ker ⊓ (pointedSubgroup ℂ).comap unitary.subtype =
      AddSubgroup.closure {z | ∃ p q : Nat.Primes, p ≠ q ∧ z = primary p + primary q} := by
  rw [kernel,paired]
  congr 1
  ext a
  constructor
  · rintro ⟨p,q,x,y,ne,h,k,rfl⟩
    exact ⟨⟨p,h.1⟩,⟨q,k.1⟩,fun e => ne (congrArg Subtype.val e),
      congrArg₂ (· + ·) (h.unique (atom ⟨p,h.1⟩)) (k.unique (atom ⟨q,k.1⟩))⟩
  rintro ⟨p,q,ne,rfl⟩
  exact ⟨_,_,_,_,fun e => ne (Subtype.ext e),atom p,atom q,rfl⟩

theorem infinite_kernel :
    Infinite ↥(psi.ker ⊓ (pointedSubgroup ℂ).comap unitary.subtype : AddSubgroup unitary) := by
  rw [kernel]
  let a : Nat.Primes := ⟨2,Nat.prime_two⟩
  let f (p : Nat.Primes) : paired := ⟨primary p + primary a,(atom p).pair (atom a)⟩
  exact Infinite.of_injective f (fun _ _ e =>
    primary_inj (add_right_cancel (congrArg Subtype.val e)))

end CatLib.Signature.Pointed
