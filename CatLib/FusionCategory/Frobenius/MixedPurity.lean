/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:05:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LineSeparation
public import CatLib.FusionCategory.Frobenius.VerticalDenominators

/-! # Purity on a principal open of affine space over a valuation ring -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

namespace Infinitesimal

open Polynomial Affine.Jets
variable {A B E : Type} [CommRing A] [CommRing B] [CommRing E] {q : ℕ}

variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {dir : J → k} {h : 0 < q} {τ : N →+* Truncated N q}
open IntermediateField Arrangement

variable [Finite G] [Infinite k] [Infinite (IsLocalRing.ResidueField V)]
    {D : Subring N} {b : MvPolynomial J V} (t : Tests V z ρ D b W)

include t

theorem translations (c : J → V) (hq : 0 < q) :
    ∃ u : integralRing D →+* Truncated (integralRing D) q,
      (∀ g a, u ((int_stable t.fixed).action g a) =
        changeRing q ((int_stable t.fixed).action g).toRingHom (u a)) ∧
      ∀ a : J → integralRing D, (∀ i, (a i).val = z i) →
      ∀ r : V →+* integralRing D, (∀ i, (r i).val = scalar V N i) →
      ∀ d : MvPolynomial J V, u (MvPolynomial.eval₂Hom r a d) = cut q (line r a c d) := by
  have : Algebra.IsSeparable (adjoin k (range z)) N := by
    let _ := MulSemiringAction.compHom N ρ
    have := t.over.galois
    have := IsGaloisGroup.isGalois G (fixedField k z) N
    exact inferInstanceAs (Algebra.IsSeparable (fixedField k z) N)
  obtain ⟨τ,A⟩ := taylor t.ind (fun i => (c i).val) hq
  let j := (integralRing D).subtype
  obtain ⟨u,e,_⟩ := restrict (f := j) (τ := τ) (integralRing D).subtype_injective hq A.red
    (fun x => t.regular A _ x.2)
  refine ⟨u,fun g a => ?_,fun a va r vr d => ?_⟩
  · apply change_inj _ (integralRing D).subtype_injective
    change changeRing q j _ = changeRing q j _
    rw [e,← RingHom.comp_apply (changeRing q j),change_comp]
    rw [show j.comp ((int_stable t.fixed).action g).toRingHom = (ρ g).toRingHom.comp j from rfl,
      ← change_comp,RingHom.comp_apply,e,A.equivariant t.ind _ (fun y m => (t.over.fixed y).mpr m g)]
    rfl
  apply change_inj _ (integralRing D).subtype_injective
  change changeRing q j _ = changeRing q j _
  have vc : j.comp r = scalar V N := RingHom.ext vr
  have vv : j ∘ a = z := funext va
  rw [e,change_cut,map_line,vc,vv]
  have eq : j.comp (MvPolynomial.eval₂Hom r a) = atVars V z := by
    apply MvPolynomial.ringHom_ext
    · intro x; rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,← RingHom.comp_apply,vc]
      exact (MvPolynomial.eval₂Hom_C _ _ _).symm
    intro x; rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',atVars,MvPolynomial.eval₂Hom_X']
    exact va x
  rw [← RingHom.comp_apply j,eq,← evaluate_map,A.base,mapLine]

theorem purity : UnramifiedAt ρ (integralRing D) := by
  intro E _ ψ g h
  by_contra ne
  obtain ⟨x,m,y,n,f,v,e⟩ := t.difference ne
  obtain ⟨c,ec⟩ := target v
  let a (i : J) : integralRing D := ⟨_,base_int (t.chart.le (poly_coord _ _ i))⟩
  let r := (scalar V N).codRestrict (integralRing D) fun b =>
    base_int (t.chart.le (poly_scalar _ _ b))
  let p := line r a c f
  have unit : IsUnit (p.eval 1) := by unfold p; rw [line_one]; exact ec.map r
  let q := p.natDegree + 1
  obtain ⟨u,act,maps⟩ := translations t c (Nat.succ_pos p.natDegree)
  let l := ((int_stable t.fixed).action g).toRingHom
  let X₀ : integralRing D := ⟨_,m⟩
  let Y₀ : integralRing D := ⟨_,n⟩
  have z : (l X₀ - X₀) * Y₀ = MvPolynomial.eval₂Hom r a f := by
    apply Subtype.ext
    change _ = (integralRing D).subtype _
    have eq : (integralRing D).subtype.comp (MvPolynomial.eval₂Hom r a) = atVars V (fun i => (a i).val) := by
      apply MvPolynomial.ringHom_ext
      · intro b; rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_C,atVars,MvPolynomial.eval₂Hom_C]; rfl
      intro i; rw [RingHom.comp_apply,MvPolynomial.eval₂Hom_X',atVars,MvPolynomial.eval₂Hom_X']; rfl
    rw [← RingHom.comp_apply,eq]
    exact e
  have kill := inert l u (act g) ψ (fun w => (h _ _ rfl).symm) X₀
  apply detect (q := q) p ψ unit (Nat.lt_succ_self _)
  unfold p
  rw [← maps a (fun _ => rfl) r (fun _ => rfl) f,← z,map_mul,map_mul,kill,
    zero_mul]

end Infinitesimal

namespace Tests

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

variable [Finite G] [Infinite k] [Infinite (IsLocalRing.ResidueField V)]
    (t : Tests V z ρ D b W)
include t

theorem free : UnramifiedAt ρ (integralRing D) := Infinitesimal.purity t

theorem etale :
    let _ := (Subring.inclusion (base_int (D := D))).toAlgebra
    Module.Finite D (integralRing D) ∧ Algebra.Etale D (integralRing D) :=
  t.free.etale (int_stable t.fixed) base_int t.invariants_eq

end Tests

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
