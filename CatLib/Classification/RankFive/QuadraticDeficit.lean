/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:21:37 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticScale
public import CatLib.Classification.RankFive.QuadraticFourier
public import CatLib.Classification.RankFive.QuadraticFive
public import CatLib.Classification.RankFive.QuadraticEight
public import CatLib.Classification.RankFive.QuadraticSector

/-! # Exclusion of the two quadratic signed pairs

In a strict deficit the rank-five signed character table would give the
two quadratic codegree pairs, the ratio pair, and the single rational
codegree of §6.2 in S. Palcoux, *Grothendieck rings of rank 5*. We derive
all their arithmetic constraints from the category.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "πq" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

attribute [local instance] fusionCategory_center FusionCategory.center
open FusionCenter.Restriction SphericalCharacter
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)

local notation "L" => dimensionField C
local notation "π₂" => (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5))
open QuadraticCharacter

namespace QuadraticRows
variable (r : QuadraticRows C)
local notation "m" => r.p.profile
local notation "ρ" => r.τ.toRingEquiv

open RankFour.QuadraticConductor

private theorem rational_sum {x y : ℝ} (mem : (x:ℂ) ∈ L)
    (act : r.τ (x:ℂ) = (y:ℂ)) : ∃ t : ℚ, (t:ℝ) = x + y := by
  let z : L := ⟨(x:ℂ),mem⟩
  refine ⟨Algebra.trace ℚ (L) z,?_⟩
  have tr : ((Algebra.trace ℚ (L) z:ℚ):ℂ) = (x:ℂ)+r.τ (x:ℂ) := (r.pair z).1
  rw [act] at tr
  exact_mod_cast tr

private theorem complementary {k : ℕ} (sf : Squarefree k) (large : 1 < k)
    (rm : (Real.sqrt k:ℂ) ∈ L) (anti : ρ (Real.sqrt k:ℂ) = -(Real.sqrt k:ℂ)) :
    ∃ U V : ℕ, (U:ℝ) = r.codeg 2/r.codeg 3 + r.codeg 3/r.codeg 2 ∧
      3 ≤ U ∧ 0 < V ∧ U^2 = 4 + fundamentalDiscriminant k * V^2 ∧
      ShortFunctional (fundamentalDiscriminant k) U V := by
  refine perron_column_unit r.pair sf large rm anti (r.codeg_mem 2) (r.dNumber 2)
    (r.codeg_action 2) (r.pos 3) r.degree23 (r.aint 2) (r.apos 2) (r.apos 3)
    (r.rational_sum (r.amem 2) (r.aaction 2)) ?_ ?_
  · rw [r.a_div,r.a_div]
    exact r.rational_sum (r.xmem 2) (r.xaction 2)
  · rw [r.a_div,r.a_div,r.div_codeg,r.div_codeg]
    exact r.remaining

/-- Extract all three quadratic pairs at the same discriminant. -/
theorem data {k g : ℕ} (sf : Squarefree k) (large : 1 < k)
    (rm : (Real.sqrt k:ℂ) ∈ L) (anti : ρ (Real.sqrt k:ℂ) = -(Real.sqrt k:ℂ))
    (four : r.codeg 4 = (g:ℝ)) (bound : 3 ≤ g) :
    Nonempty (QuadraticData (fundamentalDiscriminant k)) := by
  obtain ⟨E,eh,el,_⟩ := positive_pair r.pair sf large rm anti (r.codeg_mem 0)
    (r.dNumber 0).choose (r.codeg_action 0) (r.pos 1) r.degree01
  obtain ⟨H,hh,hl,_⟩ := positive_pair r.pair sf large rm anti (r.codeg_mem 2)
    (r.dNumber 2).choose (r.codeg_action 2) (r.pos 3) r.degree23.le
  obtain ⟨A,ah,al,_⟩ := positive_pair r.pair sf large rm anti (r.amem 1)
    (r.aint 1) (r.aaction 1) (r.apos 0) r.a01.le
  change E.lo = r.codeg 1 at el
  change H.lo = r.codeg 3 at hl
  change A.lo = r.a 0 at al
  have en : r.codeg 0 * r.codeg 1 = (E.norm:ℝ) := by rw [← eh,← el,E.product]
  have hn : r.codeg 2 * r.codeg 3 = (H.norm:ℝ) := by rw [← hh,← hl,H.product]
  have eg : E.gap = r.q 1 - r.q 0 := by
    rw [ConjugatePair.gap,eh,el,r.div_codeg,r.div_codeg]
  have hg : H.gap = r.q 3 - r.q 2 := by
    rw [ConjugatePair.gap,hh,hl,r.div_codeg,r.div_codeg]
  have pg : positiveGap E A = r.x 1 - r.x 0 := by
    rw [positiveGap,ah,al,eh,el,r.a_div,r.a_div]
  obtain ⟨U,V,w,lo,vp,pell,short⟩ := r.complementary sf large rm anti
  obtain ⟨joint,plus,minus⟩ := r.fourier sf large rm anti
  refine ⟨{
    disc := fundamentalDiscriminant_range large sf
    g := g
    large := bound
    E := E
    H := H
    A := A
    deficit := ?_
    mass := ?_
    trH := r.trace_dvd sf large rm anti ?_
    divides := ?_
    rational := ?_
    eUnit := ?_
    U := U
    V := V
    hUnit := by rw [hh,hl]; exact w
    trace := lo
    coeff := vp
    pell := pell
    short := short
    combined := by rw [pg,eg,hg]; exact joint
    ordinary := by rw [pg]; exact plus
    signed := by rw [eg,hg]; exact minus
    det := r.det_square four en hn
    norm := r.norm_form sf large rm anti four en hn
    scaled := ?_ }⟩
  · rw [al,a,r.unit]
    exact r.p.lt
  · rw [ConjugatePair.mass,ConjugatePair.mass,eh,el,hh,hl,← four]
    simp only [r.div_codeg]
    linarith only [r.qsum]
  · rw [QuadraticCharacter.ConjugatePair.sum,hh,hl]
  · have le := r.norm_le
    rw [hn,en] at le
    exact_mod_cast le
  · rw [eh,el]
    exact r.rational four
  · rw [eh,el]
    intro ne
    obtain ⟨a,b,t,three,pos,sq,_⟩ := complementary_unit r.pair sf large rm anti
      (r.codeg_mem 0) (r.dNumber 0) (r.codeg_action 0) (r.pos 1) (r.degree01.lt_of_ne ne.symm)
    exact ⟨a,b,t,three,pos,sq⟩
  · intro N same square dvd
    rw [eh,el] at same
    rw [QuadraticCharacter.ConjugatePair.sum,ah,al,eh]
    exact r.scaled four same (by rw [hn,square,Nat.cast_pow]) dvd

theorem impossible_of_three {g : ℕ} (four : r.codeg 4 = (g:ℝ)) (bound : 3 ≤ g) : False := by
  obtain ⟨k,large,sf,rm,anti⟩ := r.radical
  obtain ⟨a⟩ := r.data sf large rm anti four bound
  rcases a.discriminant_cases with h|h
  · rw [h] at a
    exact a.no_five
  · rw [h] at a
    exact a.no_eight


/-- The fixed row has codegree at least three. The second nontrivial
orbit of signed rows is disjoint from the dimension orbit. -/
theorem four_lower {g : ℕ} (four : r.codeg 4 = (g:ℝ)) : 3 ≤ g := by
  refine three_le_signed_two r.p.rank r.p.irrational r.deg (r.labels 2)
    ⟨r.τ,?_⟩ (fun σ eq => ?_) (r.labels 4) r.fixed g ?_
  · intro eq
    rw [signedQuotientCodegree_conjugate,← characterPerm_apply,r.action] at eq
    apply r.degree23.ne
    apply Complex.ofReal_injective
    rw [r.codeg_eq,r.codeg_eq,χ,χ,characterPerm_apply,characterPerm_apply,
      ← signedQuotientCodegree_conjugate,← signedQuotientCodegree_conjugate]
    exact congrArg r.γ eq
  · exact Finset.mem_compl.mp r.outside ((m).in_orbit.mpr ⟨σ,eq⟩)
  · have v := r.codeg_eq 4
    rw [four,Complex.ofReal_natCast,χ,r.fixed] at v
    exact v.symm

end QuadraticRows

/-- A strict deficit in rank five rules out a quadratic dimension field. -/
theorem SignedDeficit.no_quadratic {γ : G} (p : SignedDeficit C γ)
    (deg : Module.finrank ℚ (dimensionField C) = 2) : False := by
  obtain ⟨r⟩ := p.quadratic_rows deg
  obtain ⟨g,_,four⟩ := r.four_codegree
  exact r.impossible_of_three four (r.four_lower four)

end CatLib.RankFive
