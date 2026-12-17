/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:41:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeMotion
public import CatLib.FusionCategory.Frobenius.RegularChord

/-! # Excluding a regular diameter in prime rank

Write a,b,c for the three diameters. The shorts x,y at the endpoints
of a cross a, while u,v,s,t avoid it. If a is regular, the four
avoiding shorts commute. The five-point relation then splits the
action into commuting parts.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module RankOneUpdate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

structure HexagonAction (ρ : Representation ℂ G V) (a b c x y u v s t : G) : Prop where
  gen : ∀ H : Subgroup G, a ∈ H → b ∈ H → c ∈ H → x ∈ H → y ∈ H →
    u ∈ H → v ∈ H → s ∈ H → t ∈ H → (∀ g, Hexagon.Central g → g ∈ H) → ⊤ ≤ H
  ua : Commute (ρ u) (ρ a)
  va : Commute (ρ v) (ρ a)
  sa : Commute (ρ s) (ρ a)
  ta : Commute (ρ t) (ρ a)
  vb : Commute (ρ v) (ρ b)
  sb : Commute (ρ s) (ρ b)
  uc : Commute (ρ u) (ρ c)
  tc : Commute (ρ t) (ρ c)
  xy : Commute (ρ x) (ρ y)
  xb : Commute (ρ x) (ρ b)
  xc : Commute (ρ x) (ρ c)
  vx : Commute (ρ v) (ρ x)
  tx : Commute (ρ t) (ρ x)
  uy : Commute (ρ u) (ρ y)
  sy : Commute (ρ s) (ρ y)
  rel : Commute (a*v⁻¹*u⁻¹) (c*x⁻¹*u⁻¹)
  nx : ¬ Scalar (ρ x)
  nu : ¬ Scalar (ρ u)
  nv : ¬ Scalar (ρ v)
  ns : ¬ Scalar (ρ s)
  nt : ¬ Scalar (ρ t)

namespace HexagonAction

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {a b c x y u v s t : G}
    (d : HexagonAction ρ a b c x y u v s t)
    (irr : ρ.IsIrreducible) (prime : (finrank ℂ V).Prime) (inf : ¬ FiniteLineOrbit ρ)

omit [FiniteDimensional ℂ V] in
private theorem units {z w : G} (h : Commute (ρ z) (ρ w)) :
    Commute (ρ.toHomUnits z) (ρ.toHomUnits w) := Units.ext h.eq

include d irr prime inf

private theorem central (z : G)
    (za : Commute (ρ z) (ρ a)) (zb : Commute (ρ z) (ρ b)) (zc : Commute (ρ z) (ρ c))
    (zx : Commute (ρ z) (ρ x)) (zy : Commute (ρ z) (ρ y)) (zu : Commute (ρ z) (ρ u))
    (zv : Commute (ρ z) (ρ v)) (zs : Commute (ρ z) (ρ s)) (zt : Commute (ρ z) (ρ t)) :
    Scalar (ρ z) := by
  apply scalar_normal_prime ρ irr prime inf ⊤ (Subgroup.mem_top x) d.nx
  let H := (Subgroup.centralizer {ρ.toHomUnits z}).comap ρ.toHomUnits
  have mem (k : G) (h : Commute (ρ z) (ρ k)) : k ∈ H :=
    Subgroup.mem_centralizer_singleton_iff.mpr (units h).symm.eq
  have le := d.gen H (mem _ za) (mem _ zb) (mem _ zc) (mem _ zx) (mem _ zy)
    (mem _ zu) (mem _ zv) (mem _ zs) (mem _ zt) (fun g hg => mem g ((hg z).symm.map ρ))
  exact fun k hk => congrArg Units.val (Subgroup.mem_centralizer_singleton_iff.mp (le hk))

theorem not_regular : ¬ Regular (ρ a) := by
  intro r
  have xa : ¬ Commute (ρ x) (ρ a) := by
    intro h
    exact d.nx (d.central irr prime inf x h d.xb d.xc (.refl _) d.xy
      (r.abelian _ _ h d.ua) d.vx.symm (r.abelian _ _ h d.sa) d.tx.symm)
  have ba : Commute (ρ b) (ρ a) := by
    by_contra e
    have sc := r.transfer e d.va d.sa d.vb d.sb d.nv
      (r.transfer xa d.ta d.va d.tx d.vx d.nt d.tc)
    exact d.ns (d.central irr prime inf s d.sa d.sb sc
      (r.transfer e d.va d.sa d.vb d.sb d.nv d.vx) d.sy (r.abelian _ _ d.sa d.ua)
      (r.abelian _ _ d.sa d.va) (.refl _) (r.abelian _ _ d.sa d.ta))
  have ca : Commute (ρ c) (ρ a) := by
    by_contra e
    exact d.nu (d.central irr prime inf u d.ua (r.abelian _ _ d.ua ba) d.uc
      (r.transfer e d.ta d.ua d.tc d.uc d.nt d.tx) d.uy (.refl _)
      (r.abelian _ _ d.ua d.va) (r.abelian _ _ d.ua d.sa) (r.abelian _ _ d.ua d.ta))
  let f := ρ.toHomUnits
  let S : Set (End ℂ V)ˣ := {f x,f u,f s}
  let N := (Subgroup.centralizer S).comap f
  let H := Subgroup.normalizer (N : Set G)
  have mem {g : G} (gx : Commute (ρ g) (ρ x)) (gu : Commute (ρ g) (ρ u))
      (gs : Commute (ρ g) (ρ s)) : g ∈ N := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro k hk
    rcases (show k = f x ∨ k = f u ∨ k = f s from hk) with rfl|rfl|rfl
    · exact (units gx).symm.eq
    · exact (units gu).symm.eq
    exact (units gs).symm.eq
  have norm {g : G} (h : f g ∈ S) : g ∈ H := by
    apply Subgroup.le_normalizer_comap
    apply Subgroup.centralizer_le_normalizer
    exact Subgroup.mem_centralizer_iff.mpr fun _ hk =>
      (Subgroup.mem_centralizer_iff.mp hk _ h).symm
  have hx : x ∈ H := norm (.inl rfl)
  have hu : u ∈ H := norm (.inr (.inl rfl))
  have hs : s ∈ H := norm (.inr (.inr rfl))
  have hv : v ∈ N := mem d.vx (r.abelian _ _ d.va d.ua) (r.abelian _ _ d.va d.sa)
  have hm : N ≤ H := Subgroup.le_normalizer
  have ha : a ∈ H := by
    let k := a*v⁻¹*u⁻¹
    have avoid {g : G} (h : Commute (ρ g) (ρ a)) : Commute (f k) (f g) := by
      simp only [k,map_mul,map_inv]
      exact ((units h.symm).mul_left (units (r.abelian _ _ d.va h)).inv_left).mul_left
        (units (r.abelian _ _ d.ua h)).inv_left
    have rel : Commute (f k) (f c * (f x)⁻¹ * (f u)⁻¹) := by
      simpa only [map_mul,map_inv,k] using d.rel.map f
    have kx : Commute (f k) (f x) := by
      apply Commute.inv_right_iff.mp
      simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left] using
        ((avoid ca).inv_right.mul_right rel).mul_right (avoid d.ua)
    have hk := hm (mem (g := k) (congrArg Units.val kx.eq)
      (congrArg Units.val (avoid d.ua).eq) (congrArg Units.val (avoid d.sa).eq))
    simpa only [k,inv_mul_cancel_right] using H.mul_mem (H.mul_mem hk hu) (hm hv)
  have hN : N.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    refine d.gen H ha (hm (mem d.xb.symm (r.abelian _ _ ba d.ua) d.sb.symm))
      (hm (mem d.xc.symm d.uc.symm (r.abelian _ _ ca d.sa))) hx
      (hm (mem d.xy.symm d.uy.symm d.sy.symm)) hu (hm hv) hs
      (hm (mem d.tx (r.abelian _ _ d.ta d.ua) (r.abelian _ _ d.ta d.sa))) ?_
    exact fun g hg => hm (mem ((hg x).map ρ) ((hg u).map ρ) ((hg s).map ρ))
  exact d.nx (scalar_normal_prime ρ irr prime inf N hv d.nv _ fun g hg =>
    congrArg Units.val (Subgroup.mem_centralizer_iff.mp hg (f x) (.inl rfl)).symm)

end HexagonAction
end CatLib.Frobenius.External
