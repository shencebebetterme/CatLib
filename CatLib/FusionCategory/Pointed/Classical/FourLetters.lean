/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:07:45 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.Stabilizer
public import CatLib.GroupTheory.FourLetters.Automorphisms
public import CatLib.GroupTheory.FourLetters.Multiplier
public import CatLib.GroupTheory.FourLetters.Triangle

/-! # The Brauer–Picard groups of the two permutation groups on four letters -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.Grassmannian
open CategoryTheory FusionCenter DoubleTriple SubgroupDatum ScalarCocycle
open scoped IsMulCommutative Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
variable {G k : Type} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "S₀" => canonicalCopy (𝕜 := k) G
local notation "h₀" => trivialTwist k G
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "O" => representationOrbit (𝕜 := k) G
local notation "S" => MulAction.stabilizer (BraidedAutEquivClass k (Center (Untwisted k G))) (Subtype.val (canonicalCopy (𝕜 := k) G))


omit [Fintype G] in
def projection {H L : Subgroup G} [H.Normal] (c : L.IsComplement' H) :
    TwoFactors.Projection H := by
  let f := c.QuotientMulEquiv
  let q := QuotientGroup.mk' H
  refine ⟨L.subtype.comp (f.toMonoidHom.comp q),fun g => ?_,fun g => ?_⟩
  · change (f (f.symm (f (q g)))).val = (f (q g)).val
    rw [f.apply_symm_apply]
  · change L.subtype (f (q g)) = 1 ↔ _
    rw [map_eq_one_iff _ L.subtype_injective,map_eq_one_iff _ f.injective]
    exact QuotientGroup.eq_one_iff _

variable (d : FourLetters.Frame G) (h : Detects k d.x d.y)
include h

theorem triangle :
    ∃ y z : O, label y = diagonal kˣ d.H ∧
      FourLetters.Triangle (A) (show O from S₀) y z := by
  have a : Klein k d.H := ⟨d.x,d.hx,d.y,d.hy,h,d.mem_iff⟩
  obtain ⟨L,l⟩ := d.complement
  obtain ⟨y,e⟩ := a.point (projection l)
  have p : (label y).K = d.H := congrArg DoubleTriple.K e
  obtain ⟨j,n⟩ := h.witness
  let z := inductionClass (1 : MulAut G) j • y
  obtain ⟨q,r⟩ := a.toggle p (mt (symmetric_of_one j h.comm) n)
  have distinct (u : O) (s : (label u).K = d.H) : (show O from S₀) ≠ u := by
    intro t
    have b := (bot u).mpr (congrArg Subtype.val t.symm)
    have c := d.card
    rw [← s,b,Subgroup.card_bot] at c
    contradiction
  refine ⟨y,z,e,distinct _ p,distinct _ q,Ne.symm r,fun t => ?_,?_⟩
  · let := (label t).normalK
    let := (alt t).abelian
    by_cases b : (label t).K = ⊥
    · exact .inl (Subtype.ext ((bot t).mp b))
    exact .inr (a.two p q (d.unique _ b) (Ne.symm r))
  · obtain ⟨g,s,t⟩ := a.move p q
    exact ⟨g,Subtype.ext s,t⟩

theorem three_points : Nat.card (O) = 3 := by
  obtain ⟨_,_,_,p⟩ := triangle d h
  exact p.three

theorem symmetric_case (u : Nat.card (OuterAut G) = 1) :
    Nonempty ((A) ≃* Equiv.Perm (Fin 3)) := by
  obtain ⟨_,_,_,p⟩ := triangle d h
  exact p.symmetric (by rw [stab_card h,u])

theorem alternating_case (u : Nat.card (OuterAut G) = 2) :
    Nonempty ((A) ≃* DihedralGroup 6) := by
  obtain ⟨_,_,_,p⟩ := triangle d h
  exact p.dihedral (by rw [stab_card h,u]) (stab_exponent h u)

omit h
variable (k)

/-- Nikshych–Riepel, equation (35). -/
theorem symmetric_four :
    Nonempty (BraidedAutEquivClass k (Center (Untwisted k (Equiv.Perm (Fin 4)))) ≃*
      Equiv.Perm (Fin 3)) :=
  symmetric_case FourLetters.symm (FourLetters.symm_detects k) FourLetters.symm_outer

/-- Nikshych–Riepel, equation (36). -/
theorem alternating_four :
    Nonempty (BraidedAutEquivClass k (Center (Untwisted k (alternatingGroup (Fin 4)))) ≃*
      DihedralGroup 6) :=
  alternating_case FourLetters.alt (FourLetters.alt_detects k) FourLetters.alt_outer

end CatLib.TwistedGradedVec.Grassmannian