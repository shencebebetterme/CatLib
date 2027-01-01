/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:53:28 +08:00
-/
import integrations.gln.SeriesComparison

/-! # Both ordered assertions from a partial Euler series identity

The hypothesis concerns combinations of lower Hecke data. It contains
no upper Whittaker vector, test kernels or coset sums. The lift in the
identity may vary with the two tests.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding Deformation External
open ProductFormulaTraceTheory FunctionFieldLFunctionRoots
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {k : Type} [Field k] [Finite k] {ℓ p r n : ℕ} [Fact ℓ.Prime]
    {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
    {F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ)}

local notation "G" => GK (RatFunc k)

def CoefficientIdentity (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ))
    (F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ))
    (W : MRep G (Fin (r+2)) (seriesCut ℓ n)) : Prop :=
  ∀ u v : Outputs k (RatFunc k) s r, SeriesTest F u → SeriesTest F v →
    ∃ (w : Upper k (RatFunc k) s r) (a : seriesCut ℓ n),
      (∀ x ∉ F.T, s.factors n (w.val x) = (W (frX x)⁻¹).charpoly) ∧
      s.atDepth n (u.1 w) = a * s.atDepth n (u.2 w) ∧
      s.atDepth n (v.1 w) = a * s.atDepth n (v.2 w)

omit [Finite k] in
theorem CoefficientIdentity.agreement (place : Place s)
    (hF : F.IsAdmissibleAdditiveCharacterFrame) (w : Upper k (RatFunc k) s r)
    {W : MRep G (Fin (r+2)) (seriesCut ℓ (n+1))}
    (z : TwistedTerms p s F w.val (r+2) (n+1) W) (e : CoefficientIdentity s F W) :
    SeriesAgreement F w (n+1) := by
  intro u v hu hv
  obtain ⟨i,a,q,b,c⟩ := e u v hu hv
  have h (x) (hx : x ∉ F.T) :
      s.factors (n+1) (twist F i x) = s.factors (n+1) (twist F w x) := by
    have l := (place.twist_in_order hF x).1
    rw [twist,twist,s.factors_twist n x l (i.property x).1,s.factors_twist n x l (w.property x).1,
      q x hx,z.1]
    rfl
  have move {x y} (m : s.congruent (n+1) x y) : s.atDepth (n+1) x = s.atDepth (n+1) y := by
    obtain ⟨j,t,p⟩ := m
    rw [s.atDepth_apply _ j,s.atDepth_apply _ t,p]
  obtain ⟨a₁,a₂⟩ := hu.2 _ _ _ h
  obtain ⟨b₁,b₂⟩ := hv.2 _ _ _ h
  refine ⟨a,?_⟩
  rw [← move a₁,← move a₂,← move b₁,← move b₂]
  exact ⟨b,c⟩

def CoefficientTests (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (r : ℕ), 2 ≤ r →
    ∀ (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)), Place s → Compatible s →
    ∀ (w : Upper k (RatFunc k) s r) (B : FrameFamily k ℓ r) (b : ℕ), ∃ m ≥ b,
      ∀ (n : ℕ) (W : MRep (GK (RatFunc k)) (Fin (r+2)) (seriesCut ℓ (n+1))),
        IsOpenKernelRepresentation ⊤
          (InertiaOff₂ (Tripod.cuts k) ∪ WildInertiaOver p (Tripod.cuts k)) W →
        (∀ g, (W g).det = 1) → TwistedTerms p s (B.frame m) w.val (r+2) (n+1) W →
        CoefficientIdentity s (B.frame m) W

theorem CoefficientTests.residue (ne : ℓ ≠ p) (h : CoefficientTests ℓ p) :
    ResidueTests ℓ p := by
  intro k _ _ _ V _ _ _ ρ A D
  have size := A.rank
  have e := D.rank
  let w : Upper k (RatFunc k) D.s D.r := ⟨D.w,fun v => by
    obtain ⟨g,_,u⟩ := (D.parameters v).2.2
    refine ⟨D.parameters.integral v,(D.parameters v).2.1,?_⟩
    rw [← Multiset.card_map D.s.val,u,augmented_card,← e]⟩
  obtain ⟨ι⟩ := nonempty_padicAlgCl_ringEquiv_complex₂ padic_complex_isomorphism_holds D.family.embed
  obtain ⟨b,top⟩ := D.family.twisted_terms (p := p) D.compatible
  obtain ⟨m,hm,test⟩ := h k D.r (by omega) D.s D.place D.compatible w D.family b
  have hF := (D.family.admissible m).1
  refine ⟨m,series_comparison hF ι D.place (nonzero (k := k) ne) w (fun n => ?_)⟩
  obtain ⟨W,o,d,z⟩ := top m hm n (D.r+2) D.w (D.parameters.finite_data ne e _)
  exact (test n W o d z).agreement D.place hF w z

theorem coefficient_residue (h : Unbounded (fun ℓ _ p => CoefficientTests ℓ p)) :
    Unbounded (fun ℓ _ p => ResidueTests ℓ p) := by
  intro ℓ _ b N
  obtain ⟨p,hp,u,c⟩ := h ℓ b (max ℓ N)
  exact ⟨p,hp,(le_max_right ℓ N).trans_lt u,c.residue ((le_max_left ℓ N).trans_lt u).ne⟩

theorem coefficient_ordered (h : Unbounded (fun ℓ _ p => CoefficientTests ℓ p)) :
    OrderedForms ∧ OrderedBoundary :=
  residue_ordered (coefficient_residue h)

theorem coefficient_pentagon (h : Unbounded (fun ℓ _ p => CoefficientTests ℓ p))
    (hr : 0 < r) : PentagonTests r :=
  (residue_all_lengths (coefficient_residue h) hr 5 le_rfl).pentagon hr

theorem coefficient_boundary (h : Unbounded (fun ℓ _ p => CoefficientTests ℓ p))
    (hr : 0 < r) (n : ℕ) : RemainingBoundary n r :=
  remaining_boundary (fun m _ _ => residue_all_lengths (coefficient_residue h) hr m (by omega)) hr

open Lean in
run_cmd do
  for name in [``CoefficientIdentity.agreement,``CoefficientTests.residue,
      ``coefficient_residue,``coefficient_ordered,``coefficient_pentagon,``coefficient_boundary] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
