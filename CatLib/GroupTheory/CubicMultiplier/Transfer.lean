/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:50:24 +08:00
-/
module

public import CatLib.GroupTheory.CyclicSylowTransfer
public import Mathlib.GroupTheory.Abelianization.Defs

/-! # Transfer at three for central extensions with possibly infinite kernel -/

@[expose] public section
noncomputable section
namespace CatLib.CubicMultiplier
open Subgroup
open scoped Classical commutatorElement
set_option backward.isDefEq.respectTransparency false

universe u

variable {G H : Type} [Group G] [Group H] {E : Type u} [Group E]

/-- Every central extension has an abelian preimage of a Sylow 3-subgroup. -/
def Good (G : Type) [Group G] : Prop :=
  ∀ (E : Type u) [Group E] (f : E →* G), Function.Surjective f →
    (∀ z, f z = 1 → z ∈ center E) →
    ∃ P : Subgroup G, ¬ 3 ∣ P.index ∧ IsPGroup 3 P ∧
      ∀ x y : E, f x ∈ P → f y ∈ P → Commute x y

open scoped IsMulCommutative in
theorem Good.transfer (h : Good.{u} G) (f : E →* G) (sur : Function.Surjective f)
    (cent : ∀ z, f z = 1 → z ∈ center E) (z : E)
    (hd : z ∈ _root_.commutator E) (hk : f z = 1) (hz : z ^ 3 = 1) : z = 1 := by
  obtain ⟨P, hi, _, hc⟩ := h E f sur cent
  let Q := P.comap f
  have hn : ¬ 3 ∣ Q.index := by rwa [show Q.index = _ from P.index_comap_of_surjective sur]
  let : Q.FiniteIndex := ⟨fun e => hn (e.symm ▸ dvd_zero 3)⟩
  let : IsMulCommutative Q := ⟨⟨fun x y => Subtype.ext (hc x y x.2 y.2).eq⟩⟩
  have ht := Abelianization.commutator_subset_ker (MonoidHom.transfer (MonoidHom.id Q)) hd
  have key (n : ℕ) (g : E) (_ : g⁻¹ * z ^ n * g ∈ Q) : g⁻¹ * z ^ n * g = z ^ n := by
    rw [mem_center_iff.mp ((center E).pow_mem (cent z hk) n) g⁻¹, mul_assoc,
      inv_mul_cancel, mul_one]
  rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_pow _ _ key] at ht
  have hp : z ^ Q.index = 1 := congrArg Q.subtype ht
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (Nat.prime_three.coprime_iff_not_dvd.mpr hn)
    (orderOf_dvd_of_pow_eq_one hz) (orderOf_dvd_of_pow_eq_one hp))

theorem good_of_cyclic (P : Subgroup G) (hi : ¬ 3 ∣ P.index)
    (hp : IsPGroup 3 P) [IsCyclic P] : Good.{u} G := by
  intro E _ f _ cent
  let Q := P.comap f
  let g := (f.comp Q.subtype).codRestrict P fun x => x.property
  have hc : IsMulCommutative Q := by
    apply g.isMulCommutative_of_isCyclic_of_ker_le_center
    intro x hx
    have h := cent x (congrArg P.subtype (MonoidHom.mem_ker.mp hx))
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp h y)
  refine ⟨P, hi, hp, fun x y hx hy => ?_⟩
  exact congrArg Q.subtype (hc.is_comm.comm ⟨x,hx⟩ ⟨y,hy⟩)

theorem Good.of_equiv (e : G ≃* H) (h : Good.{u} H) : Good.{u} G := by
  intro E _ f sur cent
  obtain ⟨P, hi, hp, hc⟩ := h E (e.toMonoidHom.comp f) (e.surjective.comp sur)
    (fun z hz => cent z (e.injective (hz.trans (map_one e).symm)))
  exact ⟨P.comap e.toMonoidHom, by rwa [index_comap_of_surjective _ e.surjective],
    hp.comap_of_injective _ e.injective, hc⟩

theorem center_diff (f : E →* G) (cent : ∀ z, f z = 1 → z ∈ center E)
    {x y : E} (h : f x = f y) : x * y⁻¹ ∈ center E :=
  cent _ (by rw [map_mul, map_inv, h, mul_inv_cancel])

theorem commute_of_image (f : E →* G) (cent : ∀ z, f z = 1 → z ∈ center E)
    {x y : E} (h : Commute (f x) (f y)) {m k : ℕ}
    (hm : ¬ 3 ∣ m) (hx : f x ^ m = 1) (hy : f y ^ 3 ^ k = 1) : Commute x y := by
  have c := cent ⁅x,y⁆ (by rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, ← commutatorElement_def, h.commutator_eq])
  have hx' : ⁅x,y⁆ ^ m = 1 := by
    rw [Commute.commutatorElement_pow_left (show Commute x ⁅x,y⁆ from mem_center_iff.mp c x),
      commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp (cent _ ((map_pow f x m).trans hx)) y).symm
  have hy' : ⁅x,y⁆ ^ 3 ^ k = 1 := by
    rw [Commute.commutatorElement_pow_right (show Commute y ⁅x,y⁆ from mem_center_iff.mp c y),
      commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp (cent _ ((map_pow f y _).trans hy)) x
  exact commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes ((Nat.prime_three.coprime_iff_not_dvd.mpr hm).pow_left k)
      (orderOf_dvd_of_pow_eq_one hy') (orderOf_dvd_of_pow_eq_one hx')))

def GeneratedAway (G : Type) [Group G] : Prop :=
  ∀ K : Subgroup G, (∀ x : G, ∀ n : ℕ, ¬ 3 ∣ n → x ^ n = 1 → x ∈ K) → K = ⊤

theorem Good.prod (hG : Good.{u} G) (hH : Good.{u} H) (gen : GeneratedAway G) :
    Good.{u} (G × H) := by
  intro E _ f sur cent
  let a := (MonoidHom.fst G H).comp f
  let b := (MonoidHom.snd G H).comp f
  let A := b.ker
  let B := a.ker
  let l := a.comp A.subtype
  let r := b.comp B.subtype
  have sl : Function.Surjective l := by
    intro x
    obtain ⟨y, hy⟩ := sur (x,1)
    exact ⟨⟨y, congrArg Prod.snd hy⟩, congrArg Prod.fst hy⟩
  have sr : Function.Surjective r := by
    intro x
    obtain ⟨y, hy⟩ := sur (1,x)
    exact ⟨⟨y, congrArg Prod.fst hy⟩, congrArg Prod.snd hy⟩
  obtain ⟨P, hi, hp, cp⟩ := hG A l sl (fun x hx => mem_center_iff.mpr fun y =>
    Subtype.ext (mem_center_iff.mp (cent x (Prod.ext hx x.property)) y))
  obtain ⟨Q, hj, hq, cq⟩ := hH B r sr (fun x hx => mem_center_iff.mpr fun y =>
    Subtype.ext (mem_center_iff.mp (cent x (Prod.ext x.property hx)) y))
  refine ⟨P.prod Q, ?_, ?_, ?_⟩
  · rw [index_prod]
    exact fun h => (Nat.prime_three.dvd_mul.mp h).elim hi hj
  · intro x
    obtain ⟨i, ei⟩ := hp ⟨x.1.1, x.2.1⟩
    obtain ⟨j, ej⟩ := hq ⟨x.1.2, x.2.2⟩
    refine ⟨i+j, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change x.1.1 ^ 3 ^ (i+j) = 1
      rw [pow_add, pow_mul, show x.1.1 ^ 3 ^ i = 1 from congrArg P.subtype ei, one_pow]
    · change x.1.2 ^ 3 ^ (i+j) = 1
      rw [add_comm, pow_add, pow_mul, show x.1.2 ^ 3 ^ j = 1 from congrArg Q.subtype ej, one_pow]
  have cross (x : A) (y : B) (hy : r y ∈ Q) : Commute (x : E) (y : E) := by
    let C := (centralizer ({(y:E)} : Set E)).comap A.subtype
    have top : C.map l = ⊤ := by
      apply gen
      intro g n hn hg
      obtain ⟨w, rfl⟩ := sl g
      have fw : f w = (l w,1) := Prod.ext rfl w.2
      have fy : f y = (1,r y) := Prod.ext y.2 rfl
      obtain ⟨k,hk⟩ := hq ⟨r y,hy⟩
      have c : Commute (w : E) (y : E) := by
        apply commute_of_image f cent _ hn _ (k := k)
        · simpa [fy] using congrArg (fun z : Q => ((1 : G),(z : H))) hk
        · rw [fw,fy]; show _ * _ = _ * _; simp
        · simp [fw,hg]
      exact ⟨w, mem_centralizer_iff.mpr (by rintro _ rfl; exact c.symm.eq), rfl⟩
    obtain ⟨w,hw,he⟩ := (show l x ∈ C.map l by rw [top]; trivial)
    have c : Commute (w : E) (y : E) :=
      (show Commute (y:E) (w:E) from mem_centralizer_iff.mp
        (show (w:E) ∈ centralizer ({(y:E)} : Set E) from hw) _ rfl).symm
    have d := center_diff f cent (show f x = f w from Prod.ext he.symm
      ((show b x = 1 from x.2).trans (show b w = 1 from w.2).symm))
    simpa using (show Commute ((x:E) * (w:E)⁻¹) (y:E) from
      (mem_center_iff.mp d y).symm).mul_left c
  have split (x : E) (hx : f x ∈ P.prod Q) :
      ∃ u : A, ∃ v : B, l u ∈ P ∧ r v ∈ Q ∧ x = (u:E) * (v:E) := by
    obtain ⟨u,hu⟩ := sl (a x)
    have ha : a (u:E) = a x := hu
    have hb : b (u:E) = 1 := u.2
    refine ⟨u, ⟨(u:E)⁻¹*x, show a _ = 1 by simp [ha]⟩, hu.symm ▸ hx.1, ?_, by simp⟩
    change b ((u:E)⁻¹*x) ∈ Q
    rw [map_mul,map_inv,hb,inv_one,one_mul]
    exact hx.2
  intro x y hx hy
  obtain ⟨u,v,hu,hv,rfl⟩ := split x hx
  obtain ⟨w,z,hw,hz,rfl⟩ := split y hy
  have c : Commute (u:E) (w:E) := congrArg A.subtype (cp u w hu hw).eq
  have d : Commute (v:E) (z:E) := congrArg B.subtype (cq v z hv hz).eq
  exact (c.mul_right (cross u z hz)).mul_left ((cross w v hv).symm.mul_right d)

end CatLib.CubicMultiplier
