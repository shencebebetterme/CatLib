/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:36:05 +08:00
-/
import integrations.gln.CurvePrecision

/-! # Common trace residues on a prescribed finite quotient -/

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
def values (t : ℕ) [Fact t.Prime] [CharP k t] (u : (M₀).Unramified E q)
    (π : (M₀).G →* A) (ι : ℂ ≃+* PadicAlgCl ℓ) (ρ : Representation ℂ A V) (a : Q) :
    Set (PadicAlgCl ℓ) :=
  {z | ∃ (d : ℕ+) (x : Point E t d), IsConj ((u.classes t).frob d x) a ∧
    ι (reading π ρ (evalPoint x)) = z}

variable [Finite Q] [DiscreteTopology Q] (T : System t D π κ ι ρ S r)
    (u : (NormalExtension.generic (MvPolynomial J k)).Unramified E q)
    (c : Continuous q) (onto : Function.Surjective q) (ne : E ≠ 0) (le : D ∣ E)
    (prec : Precision t D E π ι ρ q δ)

include T c onto ne le prec in
theorem Precision.pair {d e : ℕ+} (x : Point E t d) (y : Point E t e) (diff : d ≠ e)
    (same : IsConj ((u.classes t).frob d x) ((u.classes t).frob e y)) :
    dist (ι (reading π ρ (evalPoint x))) (ι (reading π ρ (evalPoint y))) ≤ δ := by
  let M := ({sample x,sample y} : Finset (Sample J k t))
  have inj : Set.InjOn Sample.d (M : Set (Sample J k t)) := by
    intro a ha b hb h
    have h₁ : a = sample x ∨ a = sample y := by simpa [M] using ha
    have h₂ : b = sample x ∨ b = sample y := by simpa [M] using hb
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · rfl
    · exact (diff h).elim
    · exact (diff h.symm).elim
    · rfl
  obtain ⟨f,_,s,h⟩ := supply (all_classes u c onto (affine_point t ne))
    M (Finset.insert_nonempty _ _) inj 0 0
  obtain ⟨C⟩ := Line.realization c s.good u
  obtain ⟨τ,w⟩ := T.witness le s.good C
  obtain ⟨a,ca,ea⟩ := w.through (MonoidHom.id Q) continuous_id le u x (h _ (by simp [M]))
  obtain ⟨b,cb,eb⟩ := w.through (MonoidHom.id Q) continuous_id le u y (h _ (by simp [M]))
  rw [← ea,← eb]
  exact prec C (onto_curve u s C) τ w a b (ca.trans (same.trans cb.symm))

include T c onto ne le prec in
theorem Precision.classes : ClassValues (values t u π ι ρ) δ := by
  have finding := higher (all_classes u c onto (affine_point t ne))
  refine ⟨fun a => ?_,?_,?_⟩
  · obtain ⟨d,x,_,h⟩ := finding a 0
    exact ⟨_,d,x,h,rfl⟩
  · rintro a b h _ ⟨d,x,e,rfl⟩
    exact ⟨d,x,e.trans h,rfl⟩
  rintro a _ ⟨d,x,hx,rfl⟩ _ ⟨e,y,hy,rfl⟩
  obtain ⟨i,z,l,hz⟩ := finding a (max d.val e.val)
  have ld : d.val < i.val := (le_max_left _ _).trans_lt l
  have le' : e.val < i.val := (le_max_right _ _).trans_lt l
  exact close_trans (prec.pair T u c onto ne le x z
    (fun r => ld.ne (congrArg PNat.val r)) (hx.trans hz.symm))
    (prec.pair T u c onto ne le z y
      (fun r => le'.ne' (congrArg PNat.val r)) (hz.trans hy.symm))

omit [Finite Q] [Finite J] [FiniteDimensional ℂ V] in
include le in
theorem Witness.agrees {C : Specialization q (Line.parameter f) Ω₀}
    {τ : Representation ℂ Γ₀ V} (w : Witness t D E π ι ρ C τ)
    (v : ClassValues (values t u π ι ρ) δ) (h : (M₀).Unramified D π) :
    ClassValues.Agrees (values t u π ι ρ) δ C.map (fun z => ι (character τ z)) := by
  apply v.agrees_dense C.cont (w.cont (LinearMap.trace ℂ V))
  apply w.dense.mono
  rintro g ⟨d,a,ha,eq,e⟩
  obtain ⟨x,cn⟩ := ha.point ((h.shrink le).prod u)
  have l : IsConj (π a)⁻¹ (((h.shrink le).classes t).frob d x) :=
    (MonoidHom.fst _ _).map_isConj cn
  have r : IsConj (q a)⁻¹ ((u.classes t).frob d x) := (MonoidHom.snd _ _).map_isConj cn
  refine ⟨d,x,eq ▸ r.symm,congrArg ι ?_⟩
  exact (character_conj ρ l).symm.trans e.symm

end TameLine
end CatLib.Frobenius.Gln
