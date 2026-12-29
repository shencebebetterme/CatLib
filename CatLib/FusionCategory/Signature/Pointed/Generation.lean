/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:21:49 +08:00
-/
module

public import CatLib.FusionCategory.Signature.Pointed.EighthCharge
public import CatLib.FusionCategory.Signature.Pointed.Kernel
public import CatLib.FusionCategory.Signature.PointedIsing
public import CatLib.FusionCategory.Witt.PointedPrimary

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
    Presents (a • x).val (m^a) :=
  h.nsmul a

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
theorem two_square_multiple (h : Presents x.val ((2^n)^2)) :
    ∃ a : ℕ, a < 8 ∧ x = a • isingSquare := by
  have t : IsPrimitiveRoot (phase isingSquare) 8 := by
    rw [phase_isingSquare]
    exact Ising.ζ_primitive.pow_div_gcd 2 (by decide)
  obtain ⟨a,lt,eq⟩ := t.eq_pow_of_pow_eq_one h.eighth
  have u : Presents (a • isingSquare).val ((2^a)^2) := by
    rw [← pow_mul,mul_comm,pow_mul]
    exact square_presents.nsmul a
  exact ⟨a,lt,match_square Nat.prime_two h u (eq.symm.trans (phase_smul a isingSquare).symm)⟩

theorem two_square (h : Presents x.val ((2^n)^2)) :
    ∃ a : ℕ, x.val = a • (classOf Ising.model) := by
  obtain ⟨a,_,rfl⟩ := two_square_multiple h
  exact ⟨a*2,(mul_smul a 2 _).symm⟩

/-- The square-dimension part at two is precisely the even Ising cycle. -/
theorem pointedSquare_two :
    pointedSquare ℂ ⟨2,Nat.prime_two⟩ = AddSubgroup.zmultiples (2 • classOf Ising.model) := by
  apply le_antisymm
  · rintro b ⟨i,h⟩
    let v : unitary := ⟨b,h.pseudo⟩
    obtain ⟨a,_,u⟩ := two_square_multiple (x := v) h
    rw [show b = _ from congrArg Subtype.val u]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) a
  exact AddSubgroup.zmultiples_le.mpr ⟨1,square_presents⟩

/-- At an odd prime there is only one nonzero square-dimensional class. -/
theorem pointedSquare_odd {p : Nat.Primes} (ne : p.val ≠ 2)
    {a : WittGroup ℂ} (g : Presents a (p.val^2)) (nz : a ≠ 0) :
    pointedSquare ℂ p = AddSubgroup.zmultiples a := by
  have o : Odd p.val := Nat.odd_iff.mpr (p.property.eq_two_or_odd.resolve_left ne)
  let w : unitary := ⟨a,g.pseudo⟩
  have t : Atom p.val w := by
    have u : Presents w.val ((p.val^1)^2) := by rw [pow_one]; exact g
    exact (primary_alternative u p.property (Presents.odd (x:=w) g o)).resolve_left
      (fun k => nz (congrArg Subtype.val k))
  apply le_antisymm
  · rintro b ⟨i,h⟩
    let v : unitary := ⟨b,h.pseudo⟩
    rcases primary_alternative (x:=v) h p.property (Presents.odd (x:=v) h o.pow) with z|r
    · rw [show b = 0 from congrArg Subtype.val z]
      exact AddSubgroup.zero_mem _
    rw [show b = a from congrArg Subtype.val (r.unique t)]
    exact AddSubgroup.mem_zmultiples _
  exact AddSubgroup.zmultiples_le.mpr ⟨1,by rw [pow_one]; exact g⟩

variable (S : AddSubgroup (WittGroup ℂ))

theorem primary_mem (hp : p.Prime)
    (line : ∃ y, Presents y p ∧ y ∈ S)
    (spin : classOf Ising.model ∈ S)
    (plane : p ≠ 2 → ∃ y, Presents y (p^2) ∧ y ∈ S ∧ y ≠ 0)
    {a : WittGroup ℂ} (h : Presents a (p^n)) : a ∈ S := by
  obtain ⟨y,u,t⟩ := line
  suffices pointedPrimary ℂ ⟨p,hp⟩ ≤ S from this ⟨n,h⟩
  rw [pointedPrimary_eq ℂ (p := ⟨p,hp⟩) u]
  refine sup_le ?_ (AddSubgroup.zmultiples_le.mpr t)
  by_cases e : p = 2
  · subst p
    rw [pointedSquare_two,AddSubgroup.zmultiples_le]
    exact S.nsmul_mem spin 2
  obtain ⟨c,g,m,ne⟩ := plane e
  rw [pointedSquare_odd (p := ⟨p,hp⟩) e g ne,AddSubgroup.zmultiples_le]
  exact m

end CatLib.Signature.Pointed
