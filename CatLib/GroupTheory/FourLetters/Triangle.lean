/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:05:40 +08:00
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.Finite.Perm
public import CatLib.GroupTheory.Dihedral.Cyclic

/-! # Transitive actions on three points with a moving stabilizer -/

@[expose] public section
noncomputable section
namespace CatLib.FourLetters
open Equiv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open MulAction
open scoped Classical
variable {G X : Type*} [Group G] [MulAction G X]

structure Triangle (G : Type*) [Group G] {X : Type*} [MulAction G X] (x y z : X) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  cover : ∀ t : X, t=x ∨ t=y ∨ t=z
  move : ∃ g : G, g • x=x ∧ g • y=z

namespace Triangle
variable {x y z : X} (d : Triangle G x y z)
include d

theorem three : Nat.card X = 3 := by
  let f : Fin 3 → X := fun i => if i = 0 then x else if i = 1 then y else z
  have p : Function.Bijective f := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [f,d.xy,d.xz,d.yz,Ne.symm d.xy,Ne.symm d.xz,Ne.symm d.yz]
    · intro a
      rcases d.cover a with h|h|h <;> subst a
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f p)).symm.trans (Nat.card_fin _)

theorem swap_mem : ∃ g : G, toPermHom G X g = swap y z := by
  obtain ⟨g,u,v⟩ := d.move
  have a : g • z = z → False := fun e => d.yz (MulAction.injective g (v.trans e.symm))
  have b : g • z = x → False := fun e => d.xz (MulAction.injective g (u.trans e.symm))
  have w := ((d.cover (g • z)).resolve_left b).resolve_right a
  refine ⟨g,Equiv.ext fun i => ?_⟩
  change g • i = _
  rcases d.cover i with h|h|h <;> subst i <;> simp [u,v,w,swap_apply_of_ne_of_ne d.xy d.xz]

theorem fixed [Fintype X] (p : Perm X) (h : Perm.sign p ≠ 1) : ∃ a, p a = a := by
  by_contra! n
  have l := (d.cover (p x)).resolve_left (n x)
  have m := (d.cover (p y)).imp_right (fun t => t.resolve_left (n y))
  have r := (d.cover (p z)).imp_right (fun t => t.resolve_right (n z))
  apply h
  rcases l with l|l
  · have w := r.resolve_right (fun e => d.xz (p.injective (l.trans e.symm)))
    have v := m.resolve_left (fun e => d.yz (p.injective (e.trans w.symm)))
    have e : p = swap x z * swap x y := by
      apply Equiv.ext
      intro a
      rcases d.cover a with h|h|h <;> subst a <;>
        simp [l,w,v,swap_apply_of_ne_of_ne (Ne.symm d.xy) d.yz,
          swap_apply_of_ne_of_ne (Ne.symm d.xz) (Ne.symm d.yz)]
    rw [e,map_mul,Perm.sign_swap d.xz,Perm.sign_swap d.xy,neg_mul_neg,one_mul]
  · have v := m.resolve_right (fun e => d.xy (p.injective (l.trans e.symm)))
    have w := r.resolve_left (fun e => d.yz (p.injective (v.trans e.symm)))
    have e : p = swap x y * swap x z := by
      apply Equiv.ext
      intro a
      rcases d.cover a with h|h|h <;> subst a <;>
        simp [l,w,v,swap_apply_of_ne_of_ne (Ne.symm d.xy) d.yz,
          swap_apply_of_ne_of_ne (Ne.symm d.xz) (Ne.symm d.yz)]
    rw [e,map_mul,Perm.sign_swap d.xy,Perm.sign_swap d.xz,neg_mul_neg,one_mul]

variable [IsPretransitive G X]

theorem order {n : ℕ} (t : Nat.card (stabilizer G x) = n) (p : n ≠ 0) :
    Nat.card G = 3*n := by
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by rw [d.three]; decide)
  have := Nat.finite_of_card_ne_zero (show Nat.card (stabilizer G x) ≠ 0 by rwa [t])
  rw [← Nat.card_congr (orbitProdStabilizerEquivGroup G x),Nat.card_prod,t,orbit_eq_univ,
    Nat.card_congr (Equiv.Set.univ X),d.three]

theorem symmetric (t : Nat.card (stabilizer G x) = 2) :
    Nonempty (G ≃* Perm (Fin 3)) := by
  have s := d.order t (by decide)
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by rw [s]; decide)
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by rw [d.three]; decide)
  let f := toPermHom G X
  have l : f.ker ≤ stabilizer G x := fun _ h => DFunLike.congr_fun (MonoidHom.mem_ker.mp h) x
  have n : Nat.card f.ker < 2 := by
    by_contra! h
    have e := Subgroup.eq_of_le_of_card_ge l (t.le.trans h)
    obtain ⟨g,u,v⟩ := d.move
    have p : g ∈ f.ker := e.symm ▸ (show g ∈ stabilizer G x from u)
    exact d.yz ((DFunLike.congr_fun (MonoidHom.mem_ker.mp p) y).symm.trans v)
  have i : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff,← Subgroup.card_eq_one]
    have := Nat.card_pos (α := f.ker)
    omega
  have j := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨i,by rw [Nat.card_perm,d.three,s]; rfl⟩
  let e : X ≃ Fin 3 := Classical.choice (Finite.card_eq.mp (d.three.trans (Nat.card_fin 3).symm))
  exact ⟨(MulEquiv.ofBijective f j).trans e.permCongrHom⟩

theorem dihedral (t : Nat.card (stabilizer G x) = 4)
    (sqH : ∀ u : stabilizer G x, u^2=1) : Nonempty (G ≃* DihedralGroup 6) := by
  have s := d.order t (by decide)
  have := Nat.finite_of_card_ne_zero (show Nat.card G ≠ 0 by rw [s]; decide)
  have := Nat.finite_of_card_ne_zero (show Nat.card X ≠ 0 by rw [d.three]; decide)
  let := Fintype.ofFinite X
  let f := Perm.sign.comp (toPermHom G X)
  let U := f.ker
  obtain ⟨g,hg⟩ := d.swap_mem
  have sign : f g = -1 := by rw [show f g = Perm.sign (toPermHom G X g) from rfl,hg,Perm.sign_swap d.yz]
  have ng : g ∉ U := fun h => (by decide : (-1 : ℤˣ) ≠ 1) (sign.symm.trans h)
  have idx : U.index = 2 := by
    apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
    refine ⟨g,ng,fun b => ?_⟩
    rcases Int.units_eq_one_or (f b) with e|e
    · exact .inr e
    · exact .inl (MonoidHom.mem_ker.mpr (by rw [map_mul,sign,e,neg_mul_neg,one_mul]))
  have out (b : G) (h : b ∉ U) : b^2=1 := by
    obtain ⟨a,p⟩ := d.fixed (toPermHom G X b) h
    obtain ⟨w,rfl⟩ := exists_smul_eq G x a
    have q : w⁻¹*b*w ∈ stabilizer G x := by
      change _ • x = x
      rw [mul_smul,mul_smul,show b • w • x = w • x from p,inv_smul_smul]
    have h' : (MulAut.conj w⁻¹ b)^2 = 1 := by
      rw [MulAut.conj_apply,inv_inv]
      exact congrArg Subtype.val (sqH ⟨_,q⟩)
    rw [← map_pow,map_eq_one_iff _ (MulAut.conj w⁻¹).injective] at h'
    exact h'
  have flip (a : U) : MulAut.conj g a.val = a.val⁻¹ := by
    have e := out (g*a.val) (fun z => ng ((U.mul_mem_cancel_right a.property).mp z))
    rw [sq,← mul_assoc] at e
    rw [MulAut.conj_apply,show g⁻¹=g from inv_eq_of_mul_eq_one_right ((sq g).symm.trans (out g ng))]
    exact (inv_eq_of_mul_eq_one_left e).symm
  have c (a b : U) : Commute a b := by
    have e := flip (a*b)
    rw [Subgroup.coe_mul,map_mul,flip,flip,← mul_inv_rev,inv_inj] at e
    exact Subtype.ext e.symm
  have card : Nat.card U = 6 := by
    have p := U.card_mul_index
    rw [idx,s] at p
    omega
  obtain ⟨a,u⟩ := exists_prime_orderOf_dvd_card' (G := U) 2 (by rw [card]; decide)
  obtain ⟨b,v⟩ := exists_prime_orderOf_dvd_card' (G := U) 3 (by rw [card]; decide)
  have := isCyclic_of_orderOf_eq_card (a*b) (by
    rw [(c a b).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [u,v]; decide),u,v,card])
  obtain ⟨e⟩ := GeneralizedDihedral.exists_iso idx
    (mulEquivOfCyclicCardEq (G := Multiplicative (ZMod 6)) ((Nat.card_zmod 6).trans card.symm)) out
  obtain ⟨r⟩ := Dihedral.cyclic (n := 6)
  exact ⟨e.symm.trans r⟩

end Triangle
end CatLib.FourLetters