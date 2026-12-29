/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:55:32 +08:00
-/
module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Field.ZMod

/-! # Recognizing centerless affine groups

Suppose a normal subgroup of prime order has an abelian complement.
Triviality of the center forces the complement to act faithfully.
Its image in the cyclic automorphism group is determined by its order,
so any faithful action of a group of the same order gives the same
semidirect product.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct
open Subgroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {G : Type*} [Group G]

theorem faithful_complement {P K : Subgroup G} [P.Normal] [IsMulCommutative K]
    (prod : P.IsComplement' K) (z : Subsingleton (center G)) :
    Function.Injective ((MulAut.conjNormal (H := P)).comp K.subtype) := by
  apply (injective_iff_map_eq_one _).mpr
  intro k hk
  have central : k.val ∈ center G := by
    rw [mem_center_iff]
    intro x
    obtain ⟨⟨p,y⟩,rfl⟩ := prod.2 x
    change (p.val * y.val) * k.val = k.val * (p.val * y.val)
    have ck : y.val * k.val = k.val * y.val :=
      congrArg Subtype.val (isMulCommutative_iff.mp inferInstance y k)
    have cp : k.val * p.val = p.val * k.val := by
      have h : (MulAut.conjNormal k.val) p = p :=
        congrArg (fun φ : MulAut P => φ p) hk
      have hv := congrArg Subtype.val h
      rw [MulAut.conjNormal_apply] at hv
      exact mul_inv_eq_iff_eq_mul.mp hv
    rw [mul_assoc,ck,← mul_assoc,← cp,mul_assoc]
  exact Subtype.ext (congrArg (fun a : center G => a.val) (z.elim (⟨k.val,central⟩ : center G) 1))

private theorem same_action {A B U : Type*} [Group A] [Group B] [Group U] [IsCyclic U]
    [Finite A] [Finite B] (f : A →* U) (g : B →* U) (inj : Function.Injective f)
    (inj' : Function.Injective g) (card : Nat.card A = Nat.card B) :
    ∃ e : A ≃* B, ∀ a, g (e a) = f a := by
  let i := MonoidHom.ofInjective inj
  let j := MonoidHom.ofInjective inj'
  let : Finite f.range := Finite.of_equiv _ i.toEquiv
  let : Finite g.range := Finite.of_equiv _ j.toEquiv
  have he : f.range = g.range := IsCyclic.subgroup_eq_iff_card_eq.mpr
    ((Nat.card_congr i.toEquiv).symm.trans (card.trans (Nat.card_congr j.toEquiv)))
  let e := MulEquiv.subgroupCongr he
  refine ⟨i.trans (e.trans j.symm),fun a => ?_⟩
  exact congrArg Subtype.val (j.apply_symm_apply (e (i a)))

theorem semidirect_of_centerless {P K : Subgroup G} [P.Normal] [IsMulCommutative K]
    [Finite G] (prod : P.IsComplement' K) (z : Subsingleton (center G))
    {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* MulAut B) (inj : Function.Injective f)
    (card : Nat.card A = Nat.card K) (eq : Nat.card B = Nat.card P)
    (prime : (Nat.card P).Prime) : Nonempty ((B ⋊[f] A) ≃* G) := by
  let : Fact (Nat.card P).Prime := ⟨prime⟩
  let : IsCyclic P := isCyclic_of_prime_card (p := Nat.card P) rfl
  let : IsCyclic B := isCyclic_of_prime_card eq
  let : IsCyclic (MulAut P) := isCyclic_of_surjective
    (IsCyclic.mulAutMulEquiv P).symm (IsCyclic.mulAutMulEquiv P).symm.surjective
  let e : B ≃* P := mulEquivOfCyclicCardEq eq
  let g := (MulAut.conjNormal (H := P)).comp K.subtype
  obtain ⟨i,hi⟩ := same_action ((MulAut.congr e).toMonoidHom.comp f) g
    ((MulAut.congr e).injective.comp inj) (faithful_complement prod z) card
  have act (a : A) : (f a).trans e = e.trans (g (i a)) := by
    rw [hi]
    apply MulEquiv.ext
    intro b
    change e (f a b) = (MulAut.congr e (f a)) (e b)
    simp [MulAut.congr_apply]
  exact ⟨(SemidirectProduct.congr (φ₁ := f) (φ₂ := g) e i act).trans
    (SemidirectProduct.mulEquivSubgroup prod)⟩

variable [Finite G]

/-- A Sylow subgroup and a specified complement of order smaller than
the prime give the required semidirect product decomposition. -/
theorem small_complement {p : ℕ} (hp : p.Prime) (K : Subgroup G)
    (size : Nat.card G = p * Nat.card K) (lt : Nat.card K < p) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p ∧ P.IsComplement' K := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Nat.card_pos lt)
  have c : Nat.card P = p := by
    rw [P.card_eq_multiplicity,size,Nat.factorization_mul hp.ne_zero Nat.card_pos.ne',
      Finsupp.add_apply,hp.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt Nat.card_pos lt),
      Nat.add_zero,pow_one]
  have idx : P.index = Nat.card K := Nat.eq_of_mul_eq_mul_left hp.pos
    (by conv_lhs => lhs; rw [← c]
        rw [Subgroup.card_mul_index,size])
  have count : Nat.card (Sylow p G) = 1 := (card_sylow_modEq_one p G).eq_of_lt_of_lt
    ((Nat.le_of_dvd (idx.symm ▸ Nat.card_pos (α := K)) P.card_dvd_index).trans_lt
      (idx.trans_lt lt)) hp.one_lt
  let : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp count).1
  exact ⟨P.1,P.normal_of_subsingleton,c,Subgroup.isComplement'_of_coprime
    (by rw [c,size]) (by rw [c]; exact cop)⟩

end CatLib.PrimeProduct
