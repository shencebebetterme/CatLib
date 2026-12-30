/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:13:47 +08:00
-/
import integrations.gln.InertiaSums
import integrations.gln.CurveTransfer
import CatLib.FusionCategory.Frobenius.CompactCoefficients
import CatLib.FusionCategory.Frobenius.RegularTwist
import CatLib.FusionCategory.Frobenius.VectorPlace
import AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Part06

/-! # Interpreting the local factors as dimensions at a chosen inertia group

The Frobenius polynomials are supplied on complex vector spaces with two
possibly different coefficient places. Transport the Galois systems and
compute dimensions after changing place. A prolongation of each valuation
can be chosen after the comparison.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots FormalCombinationPowerSums
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open External.Companion Module FrobeniusOnCocyclesPart06

variable {ka K V F : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {l m : ℕ} [Fact l.Prime] [Fact m.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group F] [Finite F]
  {S : Finset (P ka K)} {κ : ℂ ≃+* PadicAlgCl l} {ι : ℂ ≃+* PadicAlgCl m}
  {ρ τ : Representation ℂ (GK K) V} {f : GK K →* F}

omit [Finite ka] in
def localSystem (c : PlaceContinuous κ.toRingHom ρ) : Gal K l (finrank ℂ V) := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  exact ⟨adicMatrices κ ρ,adicMatrices.cont (κ := κ) c,
    finite_coefficients_compact (f := (Units.coeHom _).comp (adicMatrices κ ρ))
      (adicMatrices.cont (κ := κ) c)⟩

variable (κ ρ) in
def frobeniusRoots (v : P ka K) : Multiset (PadicAlgCl l) :=
  (matrixPlace V κ (ρ (FunctionFieldLFunctionRoots.frX v)⁻¹)).charpoly.roots

omit [Finite ka] in
theorem roots_complex (v : P ka K) :
    (frobeniusRoots κ ρ v).map κ.symm.toRingHom =
      (ρ (FunctionFieldLFunctionRoots.frX v)⁻¹).charpoly.roots := by
  rw [frobeniusRoots,matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map,Multiset.map_map]
  exact (Multiset.map_congr rfl fun a _ => κ.symm_apply_apply a).trans (Multiset.map_id _)

/-- Purity and unramifiedness only concern the open curve. -/
structure OpenPure (S : Finset (P ka K)) (ρ : Representation ℂ (GK K) V) : Prop where
  outside : ∀ v ∉ S, ∀ g ∈ (places ka K).inertia v, ρ g = 1
  pure : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v, PureAt ρ g

theorem OpenPure.weights (h : OpenPure S ρ) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (ne : S.Nonempty) (c : PlaceContinuous κ.toRingHom ρ) :
    IsPureOffSet (localSystem c) S (frobeniusRoots κ ρ) κ.symm.toRingHom := by
  obtain ⟨_,_,hB,_⟩ := exists_bs_and_card_eq_pow hK hl
  refine ⟨ne,fun v hv => ?_⟩
  have un : (localSystem c).Unr v := by
    intro w hw g hg
    apply Units.ext
    change matrixPlace V κ (ρ g) = 1
    rw [h.outside v hv g ⟨w,hw,hg⟩,map_one]
  have a := CongruenceComparison.fx hB v
  refine ⟨⟨un,fun w hw g hg => congrArg Polynomial.roots (auxCountIdentity hB
    (LocalFactorRoots.hm _) (fun s hs x hx => congrArg Units.val (un s hs x hx)) ⟨w,hw,hg⟩ a)⟩,
    fun z hz => ?_⟩
  obtain ⟨w,hw,hg⟩ := a
  have t := Multiset.mem_map_of_mem κ.symm.toRingHom hz
  rw [roots_complex] at t
  exact h.pure v hv _ ⟨w,hw,_,hg,rfl⟩ _ t

theorem inertia_rank (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0)
    (c : PlaceContinuous κ.toRingHom ρ) {v : P ka K} {Y : Multiset (PadicAlgCl l)}
    (h : (localSystem c).HasInertiaInvariantRoots v Y)
    {s : ClosureValuationSubring K} (hs : below s = v.val) :
    Y.card = finrank ℂ (pull ρ (InertiaGroupAt s).subtype).invariants := by
  obtain ⟨_,_,hB,k⟩ := exists_bs_and_card_eq_pow hK hl
  obtain ⟨n,b,M,inj,rg,_,rfl⟩ := LocalFactorRoots.isY hB k _ h hs
  rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots,
    Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  refine (matrixPlace.inertia_rank κ ρ _ b inj (fun x => (rg x).trans ?_)).symm
  simp only [Subgroup.mem_top,forall_const,mem_inertiaGroupAt_iff]
  rfl

theorem LocalFactors.dimensions (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0) (ne : S.Nonempty)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : OpenPure S ρ) (b : OpenPure S τ)
    (eq : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v, (ρ g).charpoly = (τ g).charpoly) :
    ∃ X Y : P ka K → ℕ, (∑ v ∈ S, v.deg * X v = ∑ v ∈ S, v.deg * Y v) ∧
      ∀ (v : P ka K) (s : ClosureValuationSubring K), below s = v.val →
        X v = finrank ℂ (pull ρ (InertiaGroupAt s).subtype).invariants ∧
        Y v = finrank ℂ (pull τ (InertiaGroupAt s).subtype).invariants := by
  obtain ⟨_,_,hB,_⟩ := exists_bs_and_card_eq_pow hK hl
  obtain ⟨X,Y,x,y,e⟩ := facts.rank hK hl hm (a.weights hK hl ne c) (b.weights hK hm ne d) (by
    intro v hv
    rw [roots_complex,roots_complex]
    obtain ⟨w,hw,g⟩ := CongruenceComparison.fx hB v
    exact congrArg Polynomial.roots (eq v hv _ ⟨w,hw,_,g,rfl⟩))
  exact ⟨fun v => (X v).card,fun v => (Y v).card,e,fun v _ hs =>
    ⟨inertia_rank hK hl c (x v) hs,inertia_rank hK hm d (y v) hs⟩⟩

omit [Finite ka] in
theorem OpenPure.twist (a : OpenPure S ρ)
    (o : ∀ v ∉ S, (places ka K).Unramified f v) : OpenPure S (regularTwist f ρ) :=
  ⟨fun v hv _ m => regularTwist.trivial f (a.outside v hv _ m) (o v hv _ m),
   fun v hv _ m => regularTwist.pure f (a.pure v hv _ m)⟩

/-- The same finite cover kills inertia for both systems. No
irreducibility condition is needed for this assertion. -/
theorem LocalFactors.preserve (facts : LocalFactors) (hK : B.IsFunField ka K)
    (hl : (l : ka) ≠ 0) (hm : (m : ka) ≠ 0) (ne : S.Nonempty)
    (c : PlaceContinuous κ.toRingHom ρ) (d : PlaceContinuous ι.toRingHom τ)
    (a : OpenPure S ρ) (b : OpenPure S τ)
    (eq : ∀ v ∉ S, ∀ g ∈ (places ka K).frobenius v, (ρ g).charpoly = (τ g).charpoly)
    (o : IsOpen (f.ker : Set (GK K))) (outside : ∀ v ∉ S, (places ka K).Unramified f v)
    (kill : ∀ v ∈ S, ∀ g ∈ (places ka K).inertia v, f g = 1 → ρ g = 1) :
    ∀ v ∈ S, ∀ g ∈ (places ka K).inertia v, f g = 1 → τ g = 1 := by
  obtain ⟨X,Y,e,h⟩ := facts.dimensions hK hl hm ne (regularTwist.cont f c o)
    (regularTwist.cont f d o) (a.twist outside) (b.twist outside)
    (fun v hv g h => regularTwist.compare f (eq v hv g h))
  obtain ⟨_,_,hB,_⟩ := exists_bs_and_card_eq_pow hK hl
  have max (v : P ka K) (hv : v ∈ S) (s : ClosureValuationSubring K) (hs : below s = v.val) :
      X v = finrank ℂ ((F ⧸ (InertiaGroupAt s).map f) → V) := by
    rw [(h v s hs).1]
    exact (regularTwist.rank_eq f ρ _).mpr fun g hg =>
      kill v hv _ ⟨s,hs,mem_inertiaGroupAt_iff.mp hg⟩
  have le (v : P ka K) (hv : v ∈ S) : v.deg * Y v ≤ v.deg * X v := by
    obtain ⟨s,hs,_⟩ := CongruenceComparison.fx hB v
    rw [max v hv s hs,(h v s hs).2]
    exact Nat.mul_le_mul_left _ (regularTwist.rank_le f τ _)
  rintro v hv g ⟨s,hs,hi⟩ t
  have z := Nat.eq_of_mul_eq_mul_left (d1 hB v)
    ((Finset.sum_eq_sum_iff_of_le le).mp e.symm v hv)
  rw [max v hv s hs,(h v s hs).2] at z
  exact (regularTwist.rank_eq f τ _).mp z g (mem_inertiaGroupAt_iff.mpr hi) t

end CatLib.Frobenius.Gln
