/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 07:04:16 +08:00
-/
import integrations.gln.FieldProjection

/-! # Decomposition groups at rational sections

At a rational point over the generic base, the decomposition group
maps onto the entire absolute Galois group of the base. The kernel
acts trivially on residues. Its image in the relative quotient
therefore gives an arithmetic section.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.FunctionFieldLanglands
open IsLocalRing SpecializationValuationComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open scoped Classical
open HE LocalSystemEquidistribution FrobeniusDegreeDensity
open External.Companion
set_option synthInstance.maxHeartbeats 280000
namespace Relative
open Valuations SpecializationOpenStabilizer
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed
open SpecializationCocycleGluing

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
local notation "L₀" => FractionFieldClosure A
local notation "Ω" => FractionFieldClosure B
local notation "Γ₀" => FractionFieldGaloisGroup A
local notation "Γ" => FractionFieldGaloisGroup B
namespace Projection

variable (P : Projection A B) (b : B)
    {W : ValuationSubring (FractionFieldClosure B)} {m : W.comap P.e = ⊤}

theorem lifts (r : Rational P.e W m) (u : Γ₀) :
    ∃ g ∈ st (F := FractionRing B) W, P.q g = u := by
  let i := specialize P.e W m
  let s := RingEquiv.ofBijective i ⟨i.injective,r.surjective⟩
  let j := s.symm.toRingHom.comp (residue W)
  have ker (x : W) : j x = 0 ↔ W.valuation x.val < 1 := by
    rw [RingHom.comp_apply,map_eq_zero,residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  have eq (x : L₀) (hx : P.e x ∈ W) : j ⟨_,hx⟩ = x := s.symm_apply_apply x
  have f (x : FractionRing B) (hx : algebraMap (FractionRing B) Ω x ∈ W) :
      u (j ⟨_,hx⟩) = j ⟨_,hx⟩ := by
    obtain ⟨a,t⟩ := r x hx
    have e : j ⟨_,hx⟩ = algebraMap (FractionRing A) _ a :=
      (congrArg s.symm t).trans (s.symm_apply_apply _)
    rw [e,u.commutes]
  obtain ⟨g,h,e⟩ := SpecializationValuationComparison.surj (L := FractionRing B) W
    (u.toRingEquiv.toRingHom.comp j) j (fun x => by
      rw [RingHom.comp_apply,map_eq_zero,ker]) ker f
  refine ⟨g,h,AlgEquiv.ext fun x => ?_⟩
  have hx : P.e x ∈ W := show x ∈ W.comap P.e by rw [m]; trivial
  have t : j ⟨g (P.e x),(h _).mpr hx⟩ = u (j ⟨_,hx⟩) := e ⟨_,hx⟩ _
  rw [eq x] at t
  exact (eq (P.q g x) (by rw [P.act]; exact (h _).mpr hx)).symm.trans
    ((congrArg j (Subtype.ext (P.act g x))).trans t)

theorem inertia_of_fixing (r : Rational P.e W m) (g : Γ)
    (h : g ∈ st (F := FractionRing B) W) (d : P.q g = 1) : InertAt g W := by
  refine ⟨h,fun x hx => ?_⟩
  obtain ⟨y,hy⟩ := r.surjective (residue W ⟨x,hx⟩)
  have fy : g (P.e y) = P.e y := (P.kernel g).mp d y
  have my : P.e y ∈ W := show y ∈ W.comap P.e by rw [m]; trivial
  have z : W.valuation (P.e y - x) < 1 := by
    have e : residue W (⟨P.e y,my⟩ - ⟨x,hx⟩) = 0 := by rw [map_sub,sub_eq_zero]; exact hy
    rw [residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff] at e
    exact e
  have w := (SpecializationValuationComparison.lt_of g.toRingEquiv.toRingHom
    (V := W) (W := W) h _).mpr z
  change W.valuation (g (P.e y - x)) < 1 at w
  rw [map_sub,fy] at w
  rw [show g x - x = (P.e y - x) - (P.e y - g x) by abel]
  exact (W.valuation.map_sub _ _).trans_lt (max_lt z w)

theorem splits [UniqueFactorizationMonoid B] (f : B →+* A)
    (hf : ∀ x, f (algebraMap A B x) = x) (pr : (RingHom.ker f).IsPrincipal)
    (nb : f b ≠ 0) : (P.group b).Splits (G0 A) := by
  obtain ⟨W,m,u,r⟩ := rational P.e P.base f hf pr nb
  let H : Subgroup Γ := st W
  have closed : IsClosed (H : Set Γ) := ev_closed fun x y => y ∈ W ↔ x ∈ W
  have : CompactSpace H := isCompact_iff_compactSpace.mp closed.isCompact
  refine (P.group b).splits_of_decomposition (G0 A) H (P.lifts r) ?_
  intro g h d
  exact ⟨W,le_top,u,m,P.inertia_of_fixing r g h d⟩

end Projection

end Relative
end CatLib.Frobenius.Gln
