/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:11:43 +08:00
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.DirectSum.Module

/-! # Coordinates on independent cyclic subgroups -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open scoped DirectSum

section Sum
variable {A ι : Type*} [AddCommGroup A] [DecidableEq ι]
    {P : ι → AddSubgroup A} {T : AddSubgroup A}

theorem sum_range_of_iSup (e : iSup P = T) :
    (DirectSum.coeAddMonoidHom P).range = T := by
  subst T
  apply le_antisymm
  · rintro _ ⟨s,rfl⟩
    induction s using DirectSum.induction_on with
    | zero => rw [map_zero]; exact AddSubgroup.zero_mem _
    | of p a => rw [DirectSum.coeAddMonoidHom_of]; exact le_iSup P p a.property
    | add x y hx hy => rw [map_add]; exact AddSubgroup.add_mem _ hx hy
  refine iSup_le fun p x hx => ⟨DirectSum.of _ p ⟨x,hx⟩,?_⟩
  exact DirectSum.coeAddMonoidHom_of P p ⟨x,hx⟩

/-- Addition identifies an independent direct sum with its generated subgroup. -/
def sumEquiv (h : iSupIndep P) (e : iSup P = T) :
    (⨁ i, ↥(P i)) ≃+ T :=
  (AddMonoidHom.ofInjective (f := DirectSum.coeAddMonoidHom P)
    h.dfinsuppSumAddHom_injective).trans (AddEquiv.addSubgroupCongr (sum_range_of_iSup e))

@[simp] theorem sumEquiv_of (h : iSupIndep P) (e : iSup P = T) (i : ι) (x : P i) :
    (sumEquiv h e (DirectSum.of _ i x)).val = x.val :=
  DirectSum.coeAddMonoidHom_of P i x

variable {B : ι → Type*} [∀ i, AddCommGroup (B i)]

/-- Write each independent summand in its own coordinates. -/
def sumCoordinates (c : ∀ i, B i ≃+ P i) (h : iSupIndep P) (e : iSup P = T) :
    (⨁ i, B i) ≃+ T :=
  (DFinsupp.mapRange.addEquiv c).trans (sumEquiv h e)

@[simp] theorem sumCoordinates_of (c : ∀ i, B i ≃+ P i) (h : iSupIndep P) (e : iSup P = T)
    (i : ι) (x : B i) :
    (sumCoordinates c h e (DirectSum.of B i x)).val = (c i x).val := by
  have m : DFinsupp.mapRange.addEquiv c (DirectSum.of B i x) =
      DirectSum.of _ i (c i x) :=
    DirectSum.map_of (fun j => (c j).toAddMonoidHom) i x
  rw [sumCoordinates,AddEquiv.trans_apply,m,sumEquiv_of]

end Sum

namespace Coordinates
variable {A : Type*} [AddCommGroup A] {x y : A} {m : ℕ}
    {S T : AddSubgroup A}

/-- Every element of the subgroup has a unique tuple of coordinates. -/
theorem unique {B : Type*} [AddCommGroup B] (E : B ≃+ S) (h : x ∈ S) :
    ∃! a, (E a).val = x := by
  obtain ⟨a,e⟩ := E.surjective ⟨x,h⟩
  exact ⟨a,congrArg Subtype.val e,fun _ t => E.injective ((Subtype.ext t).trans e.symm)⟩

/-- Identify a cyclic subgroup by its displayed generator. -/
def cycle (h : addOrderOf x = m) : ZMod m ≃+ AddSubgroup.zmultiples x :=
  zmodAddEquivOfGenerator (g := ⟨x,AddSubgroup.mem_zmultiples x⟩) (by
    intro z
    obtain ⟨i,e⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨i,Subtype.ext e⟩)
    ((Nat.card_zmultiples x).trans h)

theorem cycle_intCast_val (h : addOrderOf x = m) (a : ℤ) :
    (cycle h (a : ZMod m)).val = a • x := by
  rw [cycle,zmodAddEquivOfGenerator_apply_intCast]
  rfl

theorem cycle_val [NeZero m] (h : addOrderOf x = m) (a : ZMod m) :
    (cycle h a).val = a.val • x := by
  have e : ((a.val : ℤ) : ZMod m) = a := by simp
  conv => lhs; arg 1; arg 2; rw [← e]
  rw [cycle_intCast_val,natCast_zsmul]

/-- The coordinates of an infinite cycle are integers. -/
def infiniteCycle (h : addOrderOf x = 0) : ℤ ≃+ AddSubgroup.zmultiples x :=
  cycle h

theorem infiniteCycle_val (h : addOrderOf x = 0) (a : ℤ) :
    (infiniteCycle h a).val = a • x :=
  cycle_intCast_val h a

/-- Addition on disjoint subgroups. -/
def combine (d : Disjoint S T) : S × T ≃+ ↥(S ⊔ T) := by
  let f := (S.subtype.coprod T.subtype).codRestrict (S ⊔ T) (fun a =>
    AddSubgroup.add_mem_sup a.1.property a.2.property)
  refine AddEquiv.ofBijective f ⟨fun _ _ e => AddSubgroup.add_injective_of_disjoint d
    (congrArg Subtype.val e),?_⟩
  intro a
  obtain ⟨x,h,y,g,e⟩ := AddSubgroup.mem_sup.mp a.property
  exact ⟨(⟨x,h⟩,⟨y,g⟩),Subtype.ext e⟩

theorem independent (h : addOrderOf y = 2) (ne : y ∉ S) :
    Disjoint S (AddSubgroup.zmultiples y) := by
  rw [AddSubgroup.disjoint_def]
  intro z hs hz
  obtain ⟨a,e⟩ := (cycle h).surjective ⟨z,hz⟩
  have u := (cycle_val h a).symm.trans (congrArg Subtype.val e)
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl|rfl
  · exact (show 0 = z by simpa using u).symm
  exact False.elim (ne ((show y = z by simpa [ZMod.val_one] using u).symm ▸ hs))

/-- Adjoin an independent involution to a cyclic subgroup. -/
def pair (h : addOrderOf x = m) (d : addOrderOf y = 2)
    (ne : y ∉ AddSubgroup.zmultiples x)
    (e : T = AddSubgroup.zmultiples x ⊔ AddSubgroup.zmultiples y) :
    ZMod m × ZMod 2 ≃+ T :=
  (((cycle h).prodCongr (cycle d)).trans (combine (independent d ne))).trans
    (AddEquiv.addSubgroupCongr e.symm)

theorem pair_val [NeZero m] (h : addOrderOf x = m) (d : addOrderOf y = 2)
    (ne : y ∉ AddSubgroup.zmultiples x)
    (e : T = AddSubgroup.zmultiples x ⊔ AddSubgroup.zmultiples y)
    (a : ZMod m) (b : ZMod 2) :
    (pair h d ne e (a,b)).val = a.val • x + b.val • y :=
  congrArg₂ (· + ·) (cycle_val h a) (cycle_val d b)

/-- A class with torsion-free coordinates cannot have finite additive
order unless it is zero. -/
theorem no_torsion {B : Type*} [AddCommGroup B] [HasUniqueDiv B] (E : B ≃+ S) (h : x ∈ S)
    {n : ℕ} (ne : n ≠ 0) (e : n • x = 0) : x = 0 := by
  obtain ⟨a,p⟩ := E.surjective ⟨x,h⟩
  have q : n • a = n • (0 : B) := by
    apply E.injective
    rw [map_nsmul,map_nsmul,p,map_zero,smul_zero]
    exact Subtype.ext e
  rw [nsmul_right_injective ne q,map_zero] at p
  exact congrArg Subtype.val p.symm

/-- In a sum of a free factor and a factor of bounded exponent, the
torsion subgroup is precisely the second factor. -/
theorem torsion_iff {B : Type*} [AddCommGroup B] [HasUniqueDiv B] (E : B ≃+ S)
    {d : ℕ} (hd : 0 < d) (exp : ∀ y ∈ T, d • y = 0)
    (h : x ∈ S ⊔ T) : IsOfFinAddOrder x ↔ x ∈ T := by
  refine ⟨fun t => ?_,fun b => isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d,hd,exp _ b⟩⟩
  obtain ⟨n,hn,e⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp t
  obtain ⟨y,a,z,b,rfl⟩ := AddSubgroup.mem_sup.mp h
  have u := no_torsion E a (mul_ne_zero hd.ne' hn.ne') (by
    have q := congrArg (fun w => d • w) e
    rw [mul_smul]
    simpa only [smul_add,smul_comm d n,exp z b,smul_zero,add_zero] using q)
  rwa [u,zero_add]

end Coordinates

end CatLib.Witt
