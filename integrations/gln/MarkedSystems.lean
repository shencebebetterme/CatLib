/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:26:45 +08:00
-/
import integrations.gln.TameSystems

/-! # Parabolic companions with quasi-unipotent twists
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open External.Companion.Affine Affine.NormalExtension adicCocycles
variable {J k V : Type} [Field k] [Finite k] [Finite J]
  {D : MvPolynomial J k} [IsIntegrallyClosed (MvPolynomial J k)]
  {C : Constants (generic (MvPolynomial J k)) k}
  {p ℓ m r : ℕ} [Fact ℓ.Prime] [Fact m.Prime] [Fact p.Prime] [CharP k p]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ι : ℂ ≃+* PadicAlgCl m}
  (X : OpenChart C D)
  (b : ∃ n : ℕ+, Nonempty (Point D p n))

variable {φ : X.tameGroup p ≃ₜ* X.tameGroup p} (Y : X.TameAction p φ)
  (U : ArithmeticAction φ) {E : Set (X.tameGroup p)}
  {G : Type} [Group G] [Group.FG G] {f : G →* X.tameGroup p}
  {W : Type} [Group W] [TopologicalSpace W]
  [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W] [IsTopologicalGroup W]
  {j : W →* X.tameGroup p}

theorem marked_system (full : X = OpenChart.full C D) (nz : D ≠ 0)
    (hl : ℓ ≠ p) (hm : m ≠ p) (dense : DenseRange f) (cj : Continuous j)
    (fi : j.range.FiniteIndex) (marks : E ⊆ X.tameMap p '' X.loops ⊤)
    (detect : ParabolicCurves U.embed j
      (Y.j U '' ((X.unramified.classes p).tests b).forward) E p (Nat.card k) U.lift) :
    MarkedTests V κ ι E r U (Y.j U '' ((X.unramified.classes p).tests b).forward) := by
  have de := (Y.onto U).denseRange.dense_image (Y.cont U)
    (dense_affine X.unramified X.cont X.onto b)
  refine ⟨de,?_⟩
  intro ρ c det a
  have ir := irreducible_of_pull U.embed a.irr
  have u := c.comp (Y.cont U)
  have z := irreducible_pull_dense c (Y.onto U).denseRange ir
  have wild : (generic (MvPolynomial J k)).TameCurves D p X.π (pull ρ (Y.j U)).asGroupHom :=
    fun x m h => Units.ext ((congrArg ρ (Y.tame U x m h)).trans (map_one _))
  obtain ⟨val,σ,d,h,s,t,l,g⟩ := full_tame_companion X b full hl hm wild ι u z (det.pull _)
  obtain ⟨τ,v,eq⟩ := Y.descend U d t
  subst σ
  have agree : ∀ x ∈ Y.j U '' ((X.unramified.classes p).tests b).forward,
      (ρ x).charpoly = (τ x).charpoly := by
    rintro _ ⟨y,m,rfl⟩
    exact g y m
  have pt : ∀ x ∈ Y.j U '' ((X.unramified.classes p).tests b).forward, PureAt ρ x := by
    rintro _ ⟨y,m,rfl⟩
    exact val y m
  have i := ArithmeticAction.geometric_irreducible de (κ := κ.toRingHom) c a.irr v
    (irreducible_of_pull (Y.j U) h) (fun x m => character_of_charpoly (agree x m))
  have dt := det_of_pull_dense v (Y.onto U).denseRange s
  refine ⟨τ,v,dt,⟨v.comp U.continuous_embed,i,dt.pull _,?_,?_⟩,agree⟩
  · intro x hx
    exact (Y.transfer_power U (ρ := ρ) (τ := τ) l (marks hx) r).mp (a.power x hx)
  have cover : ∀ x ∈ E, Covered (X.tameMap p '' X.loops ⊤) x := by
    intro x hx
    exact Or.inr ⟨x,marks hx,1,subset_closure (by simp)⟩
  rw [← Y.lift U] at detect
  have rig := a.rig
  rw [pull_linHom] at rig ⊢
  exact full_rigidity_transfer (ρ := ρ) (τ := τ) (κ := κ) (ι := ι) X b full nz hl hm (Y.square U) (Y.onto U)
    (X.tame_covers Fact.out) (Y.tame U) Y.degree dense cj fi cover detect
    ⟨c,a.irr,det,pt⟩ ⟨v,i,dt,fun x m => by unfold PureAt; rw [← agree x m]; exact pt x m⟩
    agree rig

open Lean in
run_cmd do
  for name in [``marked_system] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
