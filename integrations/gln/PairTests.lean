/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:48:16 +08:00
-/
import integrations.gln.DepthProportionality

/-! # Two evaluations at one coefficient depth

The new comparison uses open-kernel Galois data with the uniform
twisting formula. Both a spherical lift and a proportionality scalar
can be chosen separately for each pair at each depth.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open FunctionFieldLFunctionRoots Deformation Cv Cv.WhittakerUnfolding
open External
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type} [Field k] [Finite k] {p ℓ n r : ℕ} [Fact ℓ.Prime]
    {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
    {F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ)}
    {T : Finset (P k (RatFunc k))} {w : Sat k (RatFunc k) (PadicAlgCl ℓ)}
    {Wh : Fam k (RatFunc k) (r+2) → PadicAlgCl ℓ}
    {t t' : Fam k (RatFunc k) (r+1)} {κ κ' : Fam k (RatFunc k) (r+1) → PadicAlgCl ℓ}

local notation "G" => GK (RatFunc k)

def LiftedPair (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ))
    (F : AdditiveCharacterFrame k (RatFunc k) (PadicAlgCl ℓ))
    (W : MRep G (Fin (r+2)) (seriesCut ℓ n))
    (κ κ' : Fam k (RatFunc k) (r+1) → PadicAlgCl ℓ) (i j : Evaluation T r) : Prop :=
  ∃ (v : Sat k (RatFunc k) (PadicAlgCl ℓ)) (H : Fam k (RatFunc k) (r+2) → PadicAlgCl ℓ),
    HasRankAndHeckeDeterminant F (r+2) v ∧ Sph F v H ∧ LaurentData s.order F v ∧
    (∀ x ∉ F.T, s.factors n (v x) =
      (W (frX x)⁻¹).charpoly.scaleRoots (s.atDepth n (twistAt F x))) ∧
    Paired s n F H κ κ' i j

omit [Finite k] in
theorem LiftedPair.transfer {W : MRep G (Fin (r+2)) (seriesCut ℓ (n+1))}
    (P : Place s) (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hw : ∀ x, ∀ a ∈ w x, a ∈ s.order)
    (d : HasRankAndHeckeDeterminant F (r+2) (w.mul (chS F.pi F.ch)))
    (h : Sph F (w.mul (chS F.pi F.ch)) Wh)
    (D : LaurentData s.order F (w.mul (chS F.pi F.ch)))
    (hk : Kap F t κ) (e : κ t = 1) (hk' : Kap F t' κ') (e' : κ' t' = 1)
    (z : TwistedTerms p s F w (r+2) (n+1) W) {i j : Evaluation T r}
    (q : LiftedPair s F W κ κ' i j) : Paired s (n+1) F Wh κ κ' i j := by
  obtain ⟨v,H,d',h',D',pol,a,c⟩ := q
  have eq (x) (hx : x ∉ F.T) :
      s.factors (n+1) (w.mul (chS F.pi F.ch) x) = s.factors (n+1) (v x) := by
    rw [pol x hx,s.factors_twist n x (P.twist_in_order hF x).1 (hw x),z.1]
    rfl
  have move {b b'} (u : s.congruent (n+1) b b') : s.atDepth (n+1) b = s.atDepth (n+1) b' := by
    obtain ⟨m,l,f⟩ := u
    rw [s.atDepth_apply _ m,s.atDepth_apply _ l,f]
  refine ⟨a,fun y hy => ?_⟩
  have ad : IsAdelicFamily (gx F y.x y.ξ) := ad_single _ _
  unfold sample
  rw [move (coset_congruent hF d h d' h' D D' eq hk (by rw [e];exact s.order.one_mem) (.inl rfl) ad y.adelic),
    move (coset_congruent hF d h d' h' D D' eq hk' (by rw [e'];exact s.order.one_mem) (.inr rfl) ad y.adelic)]
  exact c y hy

def PairTests (ℓ p : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (r : ℕ), 2 ≤ r →
    ∀ (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)), Place s → Compatible s →
    ∀ w : Sat k (RatFunc k) (PadicAlgCl ℓ),
      (∀ v, (∀ x ∈ w v, x ∈ s.order) ∧ (w v).prod = 1 ∧ (w v).card = r+2) →
      ∀ (B : FrameFamily k ℓ r) (b : ℕ), ∃ m ≥ b,
      let F := B.frame m
      ∃ (T : Finset (P k (RatFunc k))) (t t' : Fam k (RatFunc k) (r+1))
        (κ κ' : Fam k (RatFunc k) (r+1) → PadicAlgCl ℓ),
        Kap F t κ ∧ κ t = 1 ∧ Kap F t' κ' ∧ κ' t' = 1 ∧
        ∀ (n : ℕ) (W : MRep (GK (RatFunc k)) (Fin (r+2)) (seriesCut ℓ (n+1))),
          IsOpenKernelRepresentation ⊤
            (InertiaOff₂ (Tripod.cuts k) ∪ WildInertiaOver p (Tripod.cuts k)) W →
          (∀ g, (W g).det = 1) → TwistedTerms p s F w (r+2) (n+1) W →
          ∀ i j : Evaluation T r, LiftedPair s F W κ κ' i j

theorem PairTests.residue (ne : ℓ ≠ p) (h : PairTests ℓ p) : ResidueTests ℓ p := by
  intro k _ _ _ V _ _ _ ρ A D
  have size := A.rank
  have e := D.rank
  have hw (v) := D.parameters.integral v
  have det (v) := (D.parameters v).2.1
  have card (v) : (D.w v).card = D.r+2 := by
    obtain ⟨g,_,u⟩ := (D.parameters v).2.2
    rw [← Multiset.card_map D.s.val,u,augmented_card,← e]
  obtain ⟨b,top⟩ := D.family.twisted_terms (p := p) D.compatible
  obtain ⟨m,hm,T,t,t',κ,κ',hk,y,hk',y',q⟩ := h k D.r (by omega) D.s D.place D.compatible
    D.w (fun v => ⟨hw v,det v,card v⟩) D.family b
  have hF := (D.family.admissible m).1
  have d : HasRankAndHeckeDeterminant (D.family.frame m) (D.r+2)
      (D.w.mul (chS (D.family.frame m).pi (D.family.frame m).ch)) := by
    apply CentralCharacter₂.WOk_mul_chS₂ hF
    refine ⟨0,1,⟨by simp,fun _ _ => rfl,fun _ _ _ => rfl⟩,fun v _ => ⟨card v,?_⟩⟩
    simp [chS,det]
  have la := D.place.laurent hF (nonzero (k := k) ne) (w := D.w) (fun v => ⟨hw v,det v⟩)
  refine ⟨m,fun Wh wh => ?_⟩
  obtain ⟨u,ku,v⟩ := compare_pairs (T := T) D.place hF d wh la hk y hk' y' (fun n i j => by
    obtain ⟨W,o,a,z⟩ := top m hm n (D.r+2) D.w (D.parameters.finite_data ne e _)
    exact (q n W o a z i j).transfer D.place hF hw d wh la hk y hk' y' z)
  exact ⟨T,t,t',κ,u,hk,y,ku,v⟩

theorem pair_residue (h : Unbounded (fun ℓ _ p => PairTests ℓ p)) :
    Unbounded (fun ℓ _ p => ResidueTests ℓ p) := by
  intro ℓ _ b N
  obtain ⟨p,hp,u,c⟩ := h ℓ b (max ℓ N)
  exact ⟨p,hp,(le_max_right ℓ N).trans_lt u,c.residue ((le_max_left ℓ N).trans_lt u).ne⟩

theorem pair_ordered (h : Unbounded (fun ℓ _ p => PairTests ℓ p)) :
    OrderedForms ∧ OrderedBoundary :=
  residue_ordered (pair_residue h)

theorem pair_pentagon (h : Unbounded (fun ℓ _ p => PairTests ℓ p)) (hr : 0 < r) :
    PentagonTests r :=
  (residue_all_lengths (pair_residue h) hr 5 le_rfl).pentagon hr

theorem pair_boundary (h : Unbounded (fun ℓ _ p => PairTests ℓ p)) (hr : 0 < r)
    (n : ℕ) : RemainingBoundary n r :=
  remaining_boundary (fun m h₆ _ => residue_all_lengths (pair_residue h) hr m (by omega)) hr

open Lean in
run_cmd do
  for name in [``LiftedPair.transfer, ``PairTests.residue, ``pair_residue, ``pair_ordered,
      ``pair_pentagon, ``pair_boundary] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
