/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticConductor
public import CatLib.Classification.RankFour.SpectrumCharacters
public import CatLib.FusionCategory.Sphericalization.ConductorEstimates
public import Mathlib.Logic.Equiv.Bool

/-! # The two quadratic Fourier estimates on the actual center

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §3 (v2).
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.QuadraticConductor
open CategoryTheory MonoidalCategory CatLib CatLib.RankFour CatLib.SelfDualSphericalization
open CatLib.FusionCenter CatLib.CharacterProjector
open scoped Classical IntermediateField
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {sd : SelfDualSimples C} {e : Fin 4 ≃ SimpleClass C} (S : QuadraticSpectrumData sd e)
  [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

/-- In degree two the two Fourier coordinates in (3.7) are differences of
reciprocal codegrees. Ordinary complementary rows only increase the left
side. The two signed pairs account for the whole signed sum. -/
theorem quadratic_estimates_of_center_congruence (hu : e 0=fusionUnitClass ℂ)
    (gap : StrictPerronBounds sd)
    (deg : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2)
    {N : ℕ} [NeZero N] (Q : CenterCongruenceAction sd N) (ξ : DirichletCharacter ℂ N)
    (action : ∀ u : (ZMod N)ˣ,
      (ξ u=1 ∧ ∀ z ∈ signedDimensionField sd, Q.conjugation u z=z) ∨
      (ξ u= -1 ∧ ∀ z ∈ signedDimensionField sd, Q.conjugation u z=S.τ z)) :
    QuadraticConductorEstimates S ξ.conductor := by
  let : FiniteDimensional ℚ (signedDimensionField sd) := (signedDimensionField_finite sd).1
  let K := signedDimensionField sd
  let σ (b : Bool) : ℂ ≃+* ℂ := if b then S.τ else RingEquiv.refl ℂ
  let η (b : Bool) : ℂ := if b then -1 else 1
  obtain ⟨fc,gc,lt,_⟩ := spectrum_conjugates S hu deg
  obtain ⟨_,hc,hd,_⟩ := signed_complement_orbit S hu gap deg
  have fm := (spectrum_root_arithmetic S hu 0 false).1
  have gm := (spectrum_root_arithmetic S hu 0 true).1
  have fb : S.τ (S.f 1:ℂ)=(S.f 0:ℂ) := fc ▸ (trace_conjugate S.pair fm).2
  have gb : S.τ (S.g 1:ℂ)=(S.g 0:ℂ) := gc ▸ (trace_conjugate S.pair gm).2
  have diff : Function.Injective fun b => ((σ b).toRatAlgEquiv.toAlgHom.comp K.val) := by
    intro i j h
    have value := DFunLike.congr_fun h ⟨_,fm⟩
    have ne : (S.f 0:ℂ)≠(S.f 1:ℂ) := by exact_mod_cast lt.ne'
    change σ i (S.f 0:ℂ) = σ j (S.f 0:ℂ) at value
    cases i <;> cases j
    · rfl
    · exact (ne (value.trans fc)).elim
    · exact (ne (value.symm.trans fc)).elim
    · rfl
  obtain ⟨O,o⟩ := cover_characters_of_spectrum sd e hu false S.f S.ordinary
  obtain ⟨I,s⟩ := cover_characters_of_spectrum sd e hu true S.g S.signed
  let cols : Fin 4 ⊕ Fin 4 → GrothendieckRing (Cover sd) →+* ℂ := Sum.elim O I
  have os (i) : O i (GrothendieckRing.of (signObject sd))=1 := (o i).2
  have isg (i) : I i (GrothendieckRing.of (signObject sd))= -1 := (s i).2
  have sep (i j) : O i ≠ I j := by
    intro h
    have one := os i
    rw [h,isg] at one
    norm_num at one
  have inj : Function.Injective cols := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl (O.injective h)
    · exact (sep _ _ h).elim
    · exact (sep _ _ h.symm).elim
    · exact congrArg Sum.inr (I.injective h)
  have orbit (u : (ZMod N)ˣ) : ∃ π : Equiv.Perm Bool, (∀ b,η b=ξ u*η (π b)) ∧
      ∀ b (W : SimpleClass (Center (Cover sd))), Q.conjugation u (σ b
        (pivotalDimension ℂ (coverPivotal sd) W.rep.1 /
        ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ (coverPivotal sd) i.rep^2)) =
        σ (π b) (pivotalDimension ℂ (coverPivotal sd) W.rep.1 /
        ∑ i : SimpleClass (Cover sd), pivotalDimension ℂ (coverPivotal sd) i.rep^2) := by
    rcases action u with ⟨v,h⟩|⟨v,h⟩
    · refine ⟨Equiv.refl _,fun b => by simp [v],fun b W => ?_⟩
      have mem := normalized_vacuum_mem sd W
      cases b
      · exact h _ mem
      · exact h _ (trace_conjugate S.pair mem).1
    · refine ⟨Equiv.boolNot,fun b => by cases b <;> simp [η,v,Equiv.boolNot],fun b W => ?_⟩
      have mem := normalized_vacuum_mem sd W
      cases b
      · exact h _ mem
      · exact (h _ (trace_conjugate S.pair mem).1).trans (trace_conjugate S.pair mem).2
  obtain ⟨one,two⟩ := ordinary_signed_conductor_bounds sd Q σ
    (conjugate_pivotal_character_injective sd σ diff) cols inj os isg ξ η
    (fun b => by cases b <;> simp [η]) orbit
  let wt (x : ℝ) := ‖(x:ℂ)⁻¹-(S.τ (x:ℂ))⁻¹‖^2
  have calcWt (h : GrothendieckRing (Cover sd) →+* ℂ) (x : ℝ) (hx : codegree h/2=(x:ℂ)) :
      ‖∑ b,η b*(σ b (codegree h/2))⁻¹‖^2=wt x := by
    rw [Fintype.sum_bool,hx]
    simp [σ,η,wt,sub_eq_neg_add]
  have wo (i) := calcWt (O i) _ (o i).1
  have wi (i) := calcWt (I i) _ (s i).1
  change (∑ i, ‖∑ b, η b*(σ b (codegree (I i)/2))⁻¹‖^2)+
    2*(∑ i, ‖∑ b, η b*(σ b (codegree (O i)/2))⁻¹‖^2) ≤ _ at one
  change (∑ i, ‖∑ b, η b*(σ b (codegree (I i)/2))⁻¹‖^2) ≤ _ at two
  simp only [wo,wi,Fin.sum_univ_four,Fintype.card_bool,Nat.cast_ofNat] at one two
  have sq {x y : ℝ} (h : S.τ (x:ℂ)=(y:ℂ)) : wt x=(1/x-1/y)^2 := by
    simp [wt,h,←Complex.ofReal_inv,←Complex.ofReal_sub,Real.norm_eq_abs,sq_abs,one_div]
  rw [sq gc,sq gb,sq hc,sq hd,sq fc,sq fb] at one
  rw [sq gc,sq gb,sq hc,sq hd] at two
  have p2 : 0≤wt (S.f 2) := sq_nonneg _
  have p3 : 0≤wt (S.f 3) := sq_nonneg _
  rw [show (4:ℝ)*2/ξ.conductor=2*(4/ξ.conductor) by ring] at one
  exact ⟨by linarith only [one,p2,p3], by linarith only [two]⟩

end CatLib.RankFour.QuadraticConductor
