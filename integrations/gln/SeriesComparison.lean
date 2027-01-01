/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:52:22 +08:00
-/
import integrations.gln.SeriesSpan

/-! # Comparison via partial series alone

The two functions of the upper Satake parameters in a test are built
out of lower eigenforms and the coefficients of partial Euler series.
Congruences are required only of the combined functions.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding Deformation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {ℓ k : ℕ} [Fact ℓ.Prime]
    {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
    {F : AdditiveCharacterFrame ka K (PadicAlgCl ℓ)}

abbrev Upper (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)) (k : ℕ) :=
  {w : Sat ka K (PadicAlgCl ℓ) // ∀ v, (∀ x ∈ w v, x ∈ s.order) ∧
    (w v).prod = 1 ∧ (w v).card = k+2}

def twist (F : AdditiveCharacterFrame ka K (PadicAlgCl ℓ)) (w : Upper ka K s k) :=
  w.val.mul (chS F.pi F.ch)

theorem twist_rank (hF : F.IsAdmissibleAdditiveCharacterFrame) (w : Upper ka K s k) :
    HasRankAndHeckeDeterminant F (k+2) (twist F w) := by
  apply CentralCharacter₂.WOk_mul_chS₂ hF
  refine ⟨0,1,⟨by simp,fun _ _ => rfl,fun _ _ _ => rfl⟩,fun v _ => ⟨(w.property v).2.2,?_⟩⟩
  simp [chS,(w.property v).2.1]

theorem twist_det (w w' : Upper ka K s k) (v : P ka K) :
    (twist F w v).prod = (twist F w' v).prod := by
  simp [twist,Sat.mul,chS,Multiset.prod_map_mul,(w.property v).2.1,
    (w'.property v).2.1,(w.property v).2.2,(w'.property v).2.2]

abbrev Outputs (ka K : Type) [Field ka] [Field K] [Algebra ka K]
    (s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)) (k : ℕ) :=
  (Upper ka K s k → PadicAlgCl ℓ) × (Upper ka K s k → PadicAlgCl ℓ)

def SeriesTest (F : AdditiveCharacterFrame ka K (PadicAlgCl ℓ)) (z : Outputs ka K s k) : Prop :=
  (∃ x ∉ F.T, F.D x = 0 ∧ ∃ b d, z ∈ expansions F x k (twist F) b d) ∧
    ∀ (m : ℕ) (i j : Upper ka K s k),
      (∀ v ∉ F.T, s.factors m (twist F i v) = s.factors m (twist F j v)) →
        s.congruent m (z.1 i) (z.1 j) ∧ s.congruent m (z.2 i) (z.2 j)

def SeriesAgreement (F : AdditiveCharacterFrame ka K (PadicAlgCl ℓ))
    (w : Upper ka K s k) (n : ℕ) : Prop :=
  ∀ u v, SeriesTest F u → SeriesTest F v → ∃ a : seriesCut ℓ n,
    s.atDepth n (u.1 w) = a * s.atDepth n (u.2 w) ∧
    s.atDepth n (v.1 w) = a * s.atDepth n (v.2 w)

theorem series_comparison (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (ι : PadicAlgCl ℓ ≃+* ℂ) (place : Place s) (unit : (Nat.card ka : SeriesClosure ℓ) ≠ 0)
    (w : Upper ka K s k) (agree : ∀ n, SeriesAgreement F w (n+1)) :
    LocalComparison s F (twist F w) k := by
  intro H hH
  have rank := fun i : Upper ka K s k => twist_rank hF i
  have la (i : Upper ka K s k) : LaurentData s.order F (twist F i) :=
    place.laurent hF unit (fun v => ⟨(i.property v).1,(i.property v).2.1⟩)
  choose W hW using fun i => w12_of purityMain_kf localAlgebraFacts_holds
    ka K (PadicAlgCl ℓ) F (k+1) hF ⟨ι⟩ _ (rank i)
  let Wh := Function.update W w H
  have he : Wh w = H := Function.update_self _ _ _
  have h (i) : Sph F (twist F i) (Wh i) := by
    by_cases e : i = w
    · rw [e,he]; exact hH
    rw [show Wh i = W i from Function.update_of_ne e _ _]
    exact hW i
  obtain ⟨t,t',κ,κ',hk,y,hk',y',q⟩ := uniform_expansion hF ι rank h
    (fun i j v _ => twist_det i j v) w
  have m : κ t ∈ s.order := y.symm ▸ s.order.one_mem
  have m' : κ' t' ∈ s.order := by
    rw [y']
    exact (la w).spherical hF (rank w) (h w) _
      (ad_map (fun _ _ => up_K matrix_identities_hold) (isAdelicFamily_tp_of_units _ _))
  let T := F.T ∪ F.D.support
  let vals : Evaluation T k → Outputs ka K s k := fun r =>
    ((fun i => sample F (Wh i) κ 1 r),(fun i => sample F (Wh i) κ' (cy (k+2) K) r))
  have test (r) : SeriesTest F (vals r) := by
    have o := r.outside
    simp only [T,Finset.mem_union,not_or,Finsupp.notMem_support_iff] at o
    obtain ⟨b,l⟩ := q r.x o.1 o.2 r.ξ r.y r.adelic
    refine ⟨⟨r.x,o.1,o.2,b,_,l⟩,fun n i j eq => ?_⟩
    exact ⟨coset_congruent hF (rank i) (h i) (rank j) (h j) (la i) (la j) eq hk m
      (.inl rfl) (ad_single _ _) r.adelic,
      coset_congruent hF (rank i) (h i) (rank j) (h j) (la i) (la j) eq hk' m'
      (.inr rfl) (ad_single _ _) r.adelic⟩
  obtain ⟨u,hu,e⟩ := compare_integral_pairs (T := T) place hF (rank w) (h w) (la w)
    hk y hk' m' (fun n i j => by
      obtain ⟨a,b,c⟩ := agree n _ _ (test i) (test j)
      refine ⟨a,fun z hz => ?_⟩
      rcases hz with rfl|hz
      · exact b
      rw [Set.mem_singleton_iff.mp hz]
      exact c)
  rw [he] at e
  exact ⟨T,t,t',κ,u,hk,y,hu,e⟩

open Lean in
run_cmd do
  let axioms ← collectAxioms ``series_comparison
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "series_comparison depends on {ax}"
  logInfo m!"series_comparison uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
