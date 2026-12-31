/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:01:15 +08:00
-/
import integrations.gln.InertiaDimensions

/-! # Unipotence of inertia for pure companions on a curve

Agreement of Frobenius polynomials on the open gives equality of invariant ranks after every finite permutation twist. The cyclic stabilizer test then detects unipotence on each inertia element. Neither system is assumed to have finite inertia or to be irreducible.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l m : ℕ} [Fact l.Prime] [Fact m.Prime]
  {S T : Finset (P ka K)} {κ : ℂ ≃+* PadicAlgCl l} {ι : ℂ ≃+* PadicAlgCl m}
  {ρ τ : Representation ℂ (GK K) V}

theorem LocalFactors.all_ranks (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : OpenPure S ρ) (b : OpenPure S τ)
    (eq : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v, (ρ g).charpoly = (τ g).charpoly)
    {v : P ka K} {s : ClosureValuationSubring K} (hs : below s = v.val) :
    Inertia.SameRanks (InertiaGroupAt s) ρ τ := by
  intro F _ _ f o X _ _
  obtain ⟨R,out⟩ := finite_branch hK f o
  let T := insert v (S ∪ R)
  have i : S ⊆ T := fun w hw => Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)
  have u (w) (hw : w ∉ T) := out w (fun t => hw
    (Finset.mem_insert_of_mem (Finset.mem_union_right S t)))
  have tw {σ : Representation ℂ (GK K) V} (p : OpenPure S σ) : OpenPure T (permutationTwist X f σ) :=
    ⟨fun w hw g hg => permutationTwist.trivial _ _
      ((p.enlarge i).outside w hw g hg) (u w hw g hg),
     fun w hw g hg => permutationTwist.pure _ _ ((p.enlarge i).pure w hw g hg)⟩
  exact facts.at_puncture hK hl hm (permutationTwist.cont X f c o) (permutationTwist.cont X f d o)
    (tw a) (tw b) (fun w hw g hg => permutationTwist.compare X f
      (eq w (fun hj => hw (i hj)) g hg)) (Finset.mem_insert_self _ _) hs

theorem LocalFactors.unipotent (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : OpenPure S ρ) (b : OpenPure S τ)
    (eq : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v, (ρ g).charpoly = (τ g).charpoly)
    (v : P ka K) (g : GK K) (hg : g ∈ (places ka K).inertia v) :
    IsNilpotent (ρ g - 1) → IsNilpotent (τ g - 1) := by
  obtain ⟨s,hs,t⟩ := hg
  obtain ⟨p,_,h,_⟩ := exists_bs_and_card_eq_pow hK hl
  have : CharP ka p := h.2.2.2.1
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  exact (inertial_relations h hs).transport
    (h.1.coprime_iff_not_dvd.mpr (mt (CharP.cast_eq_zero_iff ka p l).mpr hl)).symm
    (h.1.coprime_iff_not_dvd.mpr (mt (CharP.cast_eq_zero_iff ka p m).mpr hm)).symm
    c d (facts.all_ranks hK hl hm c d a b eq hs) g (mem_inertiaGroupAt_iff.mpr t)

theorem LocalFactors.unipotent_iff (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : OpenPure S ρ) (b : OpenPure S τ)
    (eq : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v, (ρ g).charpoly = (τ g).charpoly)
    (v : P ka K) (g : GK K) (hg : g ∈ (places ka K).inertia v) :
    IsNilpotent (ρ g - 1) ↔ IsNilpotent (τ g - 1) :=
  ⟨facts.unipotent hK hl hm c d a b eq v g hg,
    facts.unipotent hK hm hl d c b a (fun _ w _ t => (eq _ w _ t).symm) v g hg⟩

open Lean in
run_cmd do
  for name in [``LocalFactors.all_ranks, ``LocalFactors.unipotent, ``LocalFactors.unipotent_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
