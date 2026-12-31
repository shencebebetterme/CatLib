/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:34:10 +08:00
-/
import integrations.gln.FullCurves
import integrations.gln.GenericCongruence
import CatLib.FusionCategory.Frobenius.PairedSpecialization
import CatLib.FusionCategory.Frobenius.TraceClasses

/-! # One curve companion carrying two sets of Frobenius tests -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Set Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace TameLine
open External.Companion.Affine External.Companion.Affine.NormalExtension
variable {J k V : Type} [Field k] [Finite k] [Finite J] {A : ProfiniteGrp.{0}}
    [IsIntegrallyClosed (MvPolynomial J k)]
    {π : (NormalExtension.generic (MvPolynomial J k)).G →* A} {D : MvPolynomial J k}
    {t p ℓ r n : ℕ} [Fact t.Prime] [CharP k t] [Fact p.Prime] [Fact ℓ.Prime]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
    {ρ : Representation ℂ A V} {S : Set (PadicAlgCl ℓ)} {δ : ℝ}
open External.Companion.Affine.Jets Polynomial RatFuncValuations RatFuncFinitePlaces
variable {Q : Type} [Group Q] [TopologicalSpace Q]
    {q : (NormalExtension.generic (MvPolynomial J k)).G →* Q}
    {E : MvPolynomial J k} {f : J → k[X]}
local notation "R₀" => MvPolynomial J k
local notation "M₀" => NormalExtension.generic R₀
local notation "Ω₀" => Cl (RatFunc k)
local notation "Γ₀" => GK (RatFunc k)
/-- The dense tests come from the smaller open E. The individual
point tests are available on the larger open D as well. -/
structure Witness (t : ℕ) [Fact t.Prime] [CharP k t] (D E : R₀)
    (π : (M₀).G →* A) (ι : ℂ ≃+* PadicAlgCl ℓ) (ρ : Representation ℂ A V)
    (C : Specialization q (Line.parameter f) Ω₀) (τ : Representation ℂ Γ₀ V) : Prop where
  cont : PlaceContinuous ι.toRingHom τ
  dense : Dense {g : Γ₀ | ∃ (d : ℕ+) (a : (M₀).G), (M₀).Occurs E t d a ∧
    (q a)⁻¹ = C.map g ∧ character τ g = character ρ (π a)⁻¹}
  kill : ∀ v, CurveMap.Good D (Line.parameter f) v →
    ∀ g ∈ (places k (RatFunc k)).inertia v, τ g = 1
  through : ∀ {B : Type} [Group B] [TopologicalSpace B] (j : Q →* B), Continuous j →
    ∀ {Z : R₀}, D ∣ Z → ∀ u : (M₀).Unramified Z (j.comp q),
      ∀ {d : ℕ+} (x : Point Z t d), Through f (sample x) →
        ∃ g : Γ₀, IsConj (j (C.map g)) ((u.classes t).frob d x) ∧
          character τ g = reading π ρ (evalPoint x)

omit [Finite J] [IsIntegrallyClosed (MvPolynomial J k)] in
theorem good_node {d : ℕ+} (x : Point E t d) (le : D ∣ E)
    (B : PowerBasis k (Ext k t d)) (ev : ∀ j, aeval B.gen (f j) = x.val j) :
    CurveMap.Good D (Line.parameter f) (pl (some (Line.node B))) := by
  apply good (Y := (MvPolynomial.aeval f).toRingHom)
  rw [Line.mem_node]
  change aeval B.gen (MvPolynomial.aeval f D) ≠ 0
  rw [Affine.pullback_value B.gen ev]
  exact ne_zero_of_dvd_ne_zero x.property (map_dvd _ le)

variable (T : System t D π κ ι ρ S r)

include T in
theorem System.witness (le : D ∣ E) (nz : MvPolynomial.aeval f E ≠ 0)
    (C : Specialization q (Line.parameter f) Ω₀) :
    ∃ τ : Representation ℂ Γ₀ V, Witness t D E π ι ρ C τ := by
  have h := Line.param_nonzero nz
  have z := ne_zero_of_dvd_ne_zero h (map_dvd _ le)
  obtain ⟨W,e⟩ := T.un.specialize_at T.cont _ z C.point C.above
  obtain ⟨τ,c,_,_,ok⟩ := T.companion (F := k) (L := RatFunc k)
    (x := Line.parameter f) (ratFunc_isFunField k) z W
  have eq v (hv : CurveMap.Good D (Line.parameter f) v) g
      (hg : g ∈ (places k (RatFunc k)).frobenius v) :
      character τ g = character ρ (W.map g) :=
    (character_of_charpoly (ρ := pull ρ W.map) (τ := τ) (x := g) ((ok _ hv).2 _ hg)).symm
  refine ⟨τ,c,?_,fun v m => (ok _ m).1,?_⟩
  · have a := (CurveMap.good_cofinite (ratFunc_isFunField k) h).and
      (CurveMap.good_cofinite (ratFunc_isFunField k) z)
    let bad := (eventually_cofinite.mp a).toFinset
    apply (ordinary_dense (ratFunc_isFunField k) (bad := bad)).mono
    rintro g ⟨v,hv,w,m,b,fr,rfl⟩
    have r : CurveMap.Good E (Line.parameter f) v ∧ CurveMap.Good D (Line.parameter f) v :=
      of_not_not fun t => hv ((Set.Finite.mem_toFinset _).mpr t)
    obtain ⟨d,a,occ,l⟩ := CurveMap.occurs (t := t) (d := 1) (W.pair C e T.un z)
      (ratFunc_isFunField k) (pow_one _).symm r.1 m fr
    have hq : q a = C.map b := congrArg Prod.snd l
    have hp : π a = W.map b := congrArg Prod.fst l
    exact ⟨d,a,occ,by rw [hq,map_inv],by
      rw [eq v r.2 _ ⟨w,m,b,fr,rfl⟩,hp,map_inv]⟩
  intro B _ _ j cj Z dz un d x through
  obtain ⟨A,ev⟩ := through
  obtain ⟨g,m,cn⟩ := Line.value (W.pair (C.project cj) e T.un z)
    ((T.un.shrink dz).prod un) d A x ev
  have t₁ : IsConj (W.map g) (((T.un.shrink dz).classes t).frob d x) :=
    (MonoidHom.fst _ _).map_isConj cn
  refine ⟨g,(MonoidHom.snd _ _).map_isConj cn,?_⟩
  exact (eq _ (good_node x dz A ev) _ m).trans (character_conj ρ t₁)

end TameLine
end CatLib.Frobenius.Gln
