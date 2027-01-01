/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:07:38 +08:00
-/
import integrations.gln.TameTracePowers

/-! # A single integral pair of operators for each local correction

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), GaloisRepresentations/TameInertia/Main.lean.
The choice of operators precedes both the power and the representation
of the coefficient algebra.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands
open HE ProductFormulaTraceTheory InertiaGroupOfValuation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {Λ : Type} [Ring Λ] [Algebra (PadicAlgClosureIntegers₅ l) Λ]

def frobeniusSpan (l p : ℕ) [Fact l.Prime] {H : Subgroup (GK K)}
    (s : ClosureValuationSubring K) {Λ : Type} [Ring Λ] [Algebra (PadicAlgClosureIntegers₅ l) Λ]
    (π : H →* Λ) : Submodule (PadicAlgClosureIntegers₅ l) Λ :=
  Submodule.span _ {x | ∃ a b F : H, InertAt a.1 s ∧ InertAt b.1 s ∧
    F.1 = fr p H s ∧ x = π a * π F * π b}

theorem local_operators (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (H : Subgroup (GK K)) (s : ClosureValuationSubring K)
    (hH : IsOpenGaloisSubgroup₂ H) (hs : s ≠ ⊤)
    (π : H →* Λ) (ho : IsOpen (π.ker : Set H)) :
    ∃ B C : Λ, B ∈ frobeniusSpan l p s π ∧ C ∈ frobeniusSpan l p s π ∧ ∀ d (ρ : Λ →ₐ[PadicAlgClosureIntegers₅ l] Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l))
      (f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d) Y Yv,
      IsEllAdicRepUnramifiedOff H Set.univ f → (∀ g : H, f g = ρ (π g)) →
      IsInertiaInvariantRoots p H f s Y → IsInertiaInvariantRoots p H (du f) s Yv →
      ∀ k : ℕ, 1 ≤ k → ((ρ B)^k).trace - ((ρ C)^k).trace =
        psm Yv k - (p : PadicAlgClosure₃ l)^(dg p H s * k) * psm (Y.map (·⁻¹)) k := by
  let U : OpenNormalSubgroup H := ⟨⟨π.ker,ho⟩,inferInstance⟩
  obtain ⟨hp,hlp,_,_,hK⟩ := h
  have := Fact.mk hp
  have hl : l.Prime := Fact.out
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have hHc := H.isClosed_of_isOpen hH
  have hlv : s.valuation (l : Cl K) = 1 := by
    have h1 : (l : ZMod p) ≠ 0 := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1
      ((ZMod.natCast_eq_zero_iff l p).1 h)).symm
    refine root_val (N := p - 1) (by have := hp.two_le; omega) ?_
    simpa using congrArg (ZMod.castHom (dvd_refl p) (Cl K)) (ZMod.pow_card_sub_one_eq_one h1)
  obtain ⟨hφH, hφ⟩ : fr p H s ∈ H ∧ Fr p (fr p H s) s (dg p H s) := by
    obtain ⟨n, -, g, hg⟩ := PlaceFrobeniusOrbits.frEx p hK s hs
    obtain ⟨N, hN, hgN⟩ := Structure₂.pow_mem H hH g
    exact Classical.epsilon_spec (p := fun g => g ∈ H ∧ Fr p g s (dg p H s))
      (Nat.sInf_mem (s := {n | ∃ g ∈ H, Fr p g s n}) ⟨_, _, hgN, FunctionFieldLFunctionRoots₂.isFrobenius_pow hg N (by omega)⟩)
  obtain ⟨t, ht, hv⟩ := exists_uniformizer_valuation_zpow hK s hs
  obtain ⟨P, τ, hP, hτ, hn, hQ, hm, hS⟩ := Structure₂.str hl hlv t ht hv H hH
  have hPH : P ≤ H := hP.trans inf_le_left
  let N : Subgroup P := U.toSubgroup.comap (Subgroup.inclusion hPH)
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  have : Finite (H ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : N.FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
  have hcard : ¬ l ∣ Fintype.card (P ⧸ N) := AveragedTraces.card N fun a => by
    obtain ⟨m, h1, u, hu, e⟩ := hm a a.2 (Subtype.val '' (U : Set H))
      ((hH.isOpenMap_subtype_val _ U.isOpen).mem_nhds ⟨1, U.toSubgroup.one_mem, rfl⟩)
    refine ⟨m, h1, ?_⟩
    show Subgroup.inclusion hPH (a ^ m) ∈ U.toSubgroup
    rw [show Subgroup.inclusion hPH (a ^ m) = u from Subtype.ext e.symm]; exact hu
  obtain ⟨c, hc⟩ := AveragedTraces.unit hcard
  let E := c • ∑ x : P ⧸ N, π (Subgroup.inclusion hPH x.out)
  let B := π ⟨fr p H s,hφH⟩
  let L := π ⟨τ,hτ.1⟩
  have mem (i : ℕ) : L^i * B * E ∈ frobeniusSpan l p s π := by
    unfold E L
    rw [mul_smul_comm,Finset.mul_sum,← map_pow]
    apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun x _ => Submodule.subset_span ?_
    exact ⟨⟨τ,hτ.1⟩^i,Subgroup.inclusion hPH x.out,⟨fr p H s,hφH⟩,
      (ValuationInertiaSubgroup₂ s).pow_mem hτ.2 i,(hP x.out.2).2,rfl,rfl⟩
  refine ⟨B * E, ∑ i ∈ Finset.range (p ^ dg p H s), L^i * B * E,
    by simpa using mem 0,Submodule.sum_mem _ (fun i _ => mem i),?_⟩
  rintro d ρ f Y Yv ⟨hf, hfc, -⟩ matchπ ⟨e, b, A, hb, hr, hA, rfl⟩ ⟨e', b', A', hb', hr', hA', rfl⟩ k hk
  let F : P →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) :=
    { toFun := fun a => f a, map_one' := hf.1, map_mul' := fun a b => hf.2 _ (hPH a.2) _ (hPH b.2) }
  have hF : N ≤ F.ker := fun a ha => by
    have e : π (Subgroup.inclusion hPH a) = 1 := ha
    exact (matchπ _).trans ((congrArg ρ e).trans (map_one ρ))
  have hdf : IsMultiplicativeOn₄ H (du f) := ⟨by simp [du, hf.1], fun g hg h hh => by
    simp only [du]; rw [_root_.mul_inv_rev, hf.2 _ (H.inv_mem hh) _ (H.inv_mem hg), Matrix.transpose_mul]⟩
  have hdc : ContinuousOn (du f) H := by
    have c1 : Continuous fun X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) => Xᵀ := continuous_id.matrix_transpose
    have c2 : ContinuousOn (fun g : GK K => f g⁻¹) H :=
      hfc.comp (f := fun g : GK K => g⁻¹) continuous_inv.continuousOn fun g hg => H.inv_mem hg
    exact c1.comp_continuousOn c2
  obtain ⟨hu, hAi⟩ := AveragedTraces.isUnit_and_mul_eq_mul_inv_of_intertwining (F := f (fr p H s)) hb
    (by rw [← hf.2 _ hφH _ (H.inv_mem hφH), mul_inv_cancel, hf.1]) hA
  have hm := inertia_trace hPH hτ.1 hφH (fun g hg a ha => by
      obtain ⟨h1, h2⟩ : g ∈ H ∧ ∀ a, g a ∈ s ↔ a ∈ s := by
        rcases hg with rfl | rfl
        exacts [⟨hτ.1, hτ.2.1⟩, ⟨hφH, hφ.2.1⟩]
      exact ⟨hn g h1 h2 a ha, by simpa using hn g⁻¹ (H.inv_mem h1) (stab_inv h2) a ha⟩)
    (hQ (fr p H s) hφH p _ hφ) k hk (fun x : P ⧸ N => x.out) c hc hf (fun a ha => AveragedTraces.avg N F hF ⟨a, ha⟩)
    b (A⁻¹ ^ k) hb (fun v => by
      rw [hr, ← AveragedTraces.fix hHc inf_le_left hP hτ hS hf hfc v]
      exact ⟨fun h g hg => h g hg.1 hg.2, fun h g h1 h2 => h g ⟨h1, h2⟩⟩)
    (by exact AveragedTraces.pow_mul_eq_mul_pow_of_mul_eq hAi k)
    b' (A' ^ k) hb' (fun v => by
      have := AveragedTraces.fix hHc inf_le_left hP (inv_mem hτ) (fun S h1 h2 h3 => hS S h1 h2 (inv_mem_iff.1 h3)) hdf hdc v
      rw [hr']
      refine Iff.trans ⟨fun h g hg => h g hg.1 hg.2, fun h g h1 h2 => h g ⟨h1, h2⟩⟩ (this.trans ?_)
      simp only [du, inv_inv]
      exact and_congr_left' ⟨fun h g hg => by simpa only [inv_inv] using h g⁻¹ (P.inv_mem hg),
        fun h g hg => h g⁻¹ (P.inv_mem hg)⟩)
    (by
      rw [Matrix.transpose_pow]
      exact AveragedTraces.pow_mul_eq_mul_pow_of_mul_eq (by simpa only [du, inv_inv] using hA') k)
  have e : ρ E = (c : PadicAlgClosure₃ l) • ∑ x : P ⧸ N, f x.out := by
    unfold E
    rw [map_smul,map_sum]
    exact congrArg (fun A => (c : PadicAlgClosure₃ l) • A)
      (Finset.sum_congr rfl fun (x : P ⧸ N) _ => (matchπ (Subgroup.inclusion hPH x.out)).symm)
  have b₁ : ρ B = f (fr p H s) := (matchπ _).symm
  have b₂ : ρ L = f τ := (matchπ _).symm
  rw [← TopologicallyUnipotent.roots_inv A hu,
    TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ k hk,
    TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ k hk,pow_mul]
  simp only [map_mul,map_sum,map_pow,b₁,b₂,e]
  rw [Nat.cast_pow] at hm
  exact hm

open Lean in
run_cmd do
  let axioms ← collectAxioms ``local_operators
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "local_operators depends on {ax}"
  logInfo m!"local_operators uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
