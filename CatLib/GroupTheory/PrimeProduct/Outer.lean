/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:48:02 +08:00
-/
module

public import CatLib.GroupTheory.PrimeProduct.Inner
public import CatLib.GroupTheory.OuterCohomology

/-! # The group of outer automorphisms in order pq -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct.Frame
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
variable {p q : ℕ} [hq : Fact q.Prime] {G : Type} [Group G]
variable (D : Frame p q G)

variable [hp : Fact p.Prime]

def stretch (u : (ZMod q)ˣ) (x : G) : G := D.r (u.val * D.shift x) * D.projection x

omit hp in
@[simp] theorem shift_stretch (u : (ZMod q)ˣ) (x : G) :
    D.shift (D.stretch u x) = u.val * D.shift x := (D.read _ _).1

omit hp in
@[simp] theorem scale_stretch (u : (ZMod q)ˣ) (x : G) :
    D.scale (D.stretch u x) = D.scale x := by
  rw [stretch,map_mul,D.scale_r,one_mul,D.scale_proj]

theorem compose (u v : (ZMod q)ˣ) (x : G) : D.stretch (u*v) x = D.stretch u (D.stretch v x) :=
  D.affine_ext (by simp [mul_assoc]) (by simp)

@[simp] theorem stretch_one (x : G) : D.stretch 1 x = x := D.affine_ext (by simp) (by simp)

def dilation : (ZMod q)ˣ →* MulAut G :=
  MonoidHom.mk' (fun u => {
    toFun := D.stretch u
    invFun := D.stretch u⁻¹
    left_inv := fun g => by rw [← D.compose,inv_mul_cancel,D.stretch_one]
    right_inv := fun g => by rw [← D.compose,mul_inv_cancel,D.stretch_one]
    map_mul' := by
      intro x y
      apply D.affine_ext
      · rw [D.shift_stretch,(D.parts x y).1,(D.parts _ _).1,D.shift_stretch,
          D.shift_stretch,D.scale_stretch,mul_add,mul_left_comm u.val (D.scale x).val]
      rw [D.scale_stretch,map_mul,map_mul,D.scale_stretch,D.scale_stretch] })
    (fun u v => MulEquiv.ext (D.compose u v))

theorem dilation_r (u : (ZMod q)ˣ) (i : ZMod q) : D.dilation u (D.r i) = D.r (u.val*i) := by
  change D.stretch u _ = _
  simp [stretch]

def project : (ZMod q)ˣ →* OuterAut G := (outer G).comp D.dilation

theorem surjective : Function.Surjective D.project := by
  intro x
  obtain ⟨f,rfl⟩ := (QuotientGroup.mk'_surjective (MulAut.conj (G := G)).range) x
  obtain ⟨u,e⟩ := D.aut_r f
  obtain ⟨a,h⟩ := D.fixed (D.dilation u⁻¹ * f) (by
    change D.dilation u⁻¹ (f (D.r 1)) = _
    rw [e,D.dilation_r,Units.inv_mul])
  refine ⟨u,show outer G (D.dilation u) = outer G f from ?_⟩
  have t := (outer_eq_one _).mpr ⟨_,h⟩
  rw [map_mul,map_inv,map_inv,inv_mul_eq_one] at t
  exact t

theorem kernel : D.project.ker = D.slopes.range := by
  ext u
  change outer G (D.dilation u) = 1 ↔ _
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (outer_eq_one _).mp h
    have e := D.dilation_r u 1
    rw [hx,MulAut.conj_apply,D.conj,mul_one,mul_one] at e
    exact ⟨D.projection x,(D.scale_proj _).trans (Units.ext (D.inj e))⟩
  rintro ⟨x,rfl⟩
  apply (outer_eq_one _).mpr
  apply D.inner
  exact isConj_iff.mpr ⟨x,by rw [D.conj,D.dilation_r]; rfl⟩

def outerEquiv : ((ZMod q)ˣ ⧸ D.slopes.range) ≃* OuterAut G :=
  (QuotientGroup.quotientMulEquivOfEq D.kernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective D.project D.surjective)

theorem slopes_card : Nat.card D.slopes.range = p :=
  (Nat.card_congr (MonoidHom.ofInjective D.faithful).toEquiv.symm).trans D.ck

theorem quotient_card : Nat.card ((ZMod q)ˣ ⧸ D.slopes.range) = (q-1)/p := by
  rw [← Subgroup.index_eq_card,Subgroup.index_eq_card_div,D.slopes_card,
    Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hq.out]

/-- Nikshych–Riepel, Lemma 10.1. -/
def outerCyclic (D : Frame p q G) : Multiplicative (ZMod ((q-1)/p)) ≃* OuterAut G := by
  let : IsCyclic ((ZMod q)ˣ ⧸ D.slopes.range) := isCyclic_of_surjective
    (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  exact (mulEquivOfCyclicCardEq ((show Nat.card (Multiplicative (ZMod ((q-1)/p))) = (q-1)/p
    from Nat.card_zmod _).trans D.quotient_card.symm)).trans D.outerEquiv

end CatLib.PrimeProduct.Frame