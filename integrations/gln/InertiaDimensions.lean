/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:00:36 +08:00
-/
import integrations.gln.IsolatingCover
import CatLib.FusionCategory.Frobenius.QuasiRigid.RankIsolation

/-! # Comparing invariant dimensions place by place

Apply the comparison of sums to the regular twist by a cover with large ramification away from the puncture of interest. All new bad places contribute equally to the two sides since the original representations are unramified there.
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

omit [Finite ka] in
theorem OpenPure.enlarge (h : OpenPure S ρ) (t : S ⊆ T) : OpenPure T ρ :=
  ⟨fun v hv => h.outside v (fun m => hv (t m)),fun v hv => h.pure v (fun m => hv (t m))⟩

/-- Divide the total weighted rank by the order of the covering group.
The integer quotient recovers the selected rank times the residue degree. -/
theorem LocalFactors.at_puncture (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : OpenPure S ρ) (b : OpenPure S τ)
    (eq : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v, (ρ g).charpoly = (τ g).charpoly)
    {v : P ka K} (hv : v ∈ S) {s : ClosureValuationSubring K} (hs : below s = v.val) :
    finrank ℂ (pull ρ (InertiaGroupAt s).subtype).invariants =
    finrank ℂ (pull τ (InertiaGroupAt s).subtype).invariants := by
  obtain ⟨p,_,h,_⟩ := exists_bs_and_card_eq_pow hK hl
  let r := finrank ℂ V
  let D (w : P ka K) := w.deg
  let z := ∑ w ∈ S, D w * r
  obtain ⟨F,_,_,f,o,un,ram⟩ := Branch.isolate h v S z
  obtain ⟨R,outside⟩ := finite_branch hK f o
  let T := S ∪ R
  have i : S ⊆ T := Finset.subset_union_left
  have u (w) (hw : w ∉ T) := outside w (fun t => hw (Finset.mem_union_right S t))
  obtain ⟨X,Y,e,k⟩ := facts.dimensions hK hl hm ⟨v,i hv⟩ (regularTwist.cont f c o)
    (regularTwist.cont f d o) ((a.enlarge i).twist u) ((b.enlarge i).twist u)
    (fun w hw g hg => regularTwist.compare f (eq w (fun m => hw (i m)) g hg))
  refine Inertia.isolate (d := D) (k := Nat.card F) (r := r) i hv Nat.card_pos (d1 h v)
    e ?_ ?_ ?_ ?_ ?_
  · intro w _ nw
    obtain ⟨t,ht,_⟩ := CongruenceComparison.fx h w
    rw [(k w t ht).1,(k w t ht).2]
    exact ((regularTwist.rank_eq f ρ _).mpr (fun g hg _ =>
      a.outside w nw _ ⟨t,ht,mem_inertiaGroupAt_iff.mp hg⟩)).trans
      ((regularTwist.rank_eq f τ _).mpr (fun g hg _ =>
        b.outside w nw _ ⟨t,ht,mem_inertiaGroupAt_iff.mp hg⟩)).symm
  · intro w hw ne
    obtain ⟨t,ht,m⟩ := ram w hw ne
    rw [(k w t ht).1]
    exact (Nat.mul_le_mul_right _ m).trans (regularTwist.rank_bound f ρ _)
  · intro w hw ne
    obtain ⟨t,ht,m⟩ := ram w hw ne
    rw [(k w t ht).2]
    exact (Nat.mul_le_mul_right _ m).trans (regularTwist.rank_bound f τ _)
  · rw [(k v s hs).1]
    exact regularTwist.rank_trivial f ρ _ (un _ hs)
  rw [(k v s hs).2]
  exact regularTwist.rank_trivial f τ _ (un _ hs)

open Lean in
run_cmd do
  for name in [``LocalFactors.at_puncture] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
