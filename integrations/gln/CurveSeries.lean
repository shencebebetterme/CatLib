/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:06:56 +08:00
-/
import integrations.gln.ConstantField
import AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part06
import CatLib.FusionCategory.Frobenius.CurvePlaces

/-! # Relating Frobenius point counts to the partial L-function on a curve

We use the transpose of the inverse matrix, so that the reciprocal
roots at a good place are the eigenvalues of the arithmetic Frobenius
on the given system. The degree convention is handled by gln's
local-factor comparison.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open LocalFactorRoots MultisetOfRthRoots
open Module Matrix

namespace AffineCurve

variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ A V}
  {i : M →* A} (C : AffineCurve i p)
local notation "L" => PadicAlgCl ℓ

def cut : Finset (P C.k C.K) :=
  (C.few.preimage (f := fun x : P C.k C.K => x.val) Subtype.val_injective.injOn).toFinset

omit [Fact p.Prime] in
theorem mem_cut (x : P C.k C.K) : x ∈ C.cut ↔ x.val ∈ C.Z :=
  Set.Finite.mem_toFinset _

omit [Fact p.Prime] in
theorem some_cut : C.cut.Nonempty := by
  obtain ⟨v,hv,ne⟩ := C.puncture
  obtain ⟨s,h⟩ := RankOneTwistsMain.up1 v
  obtain ⟨x,hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := C.k)
    (RankOneTwistsMain.nt (h ▸ ne))
  exact ⟨x,(C.mem_cut x).mpr (by rwa [hx,h])⟩

/-- A geometric Frobenius is inverted once in forming the dual system. -/
def dual (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ) :
    Gal C.K ℓ (finrank ℂ V) :=
  let h := C.adic c e
  let f : GK C.K →* Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) L :=
    ⟨⟨C.dualMatrix κ ρ,h.1.1⟩,fun g k => h.1.2 g trivial k trivial⟩
  ⟨f.toHomUnits,continuousOn_univ.mp h.2.1,by
    obtain ⟨E,u,v⟩ := h.2.2.1
    exact ⟨E,u,fun g => v g trivial⟩⟩

variable (κ ρ) in
def localRoots : Sat C.k C.K L := fun v =>
  (C.dualMatrix κ ρ (FunctionFieldLFunctionRoots.frX v)⁻¹).charpoly.roots

theorem has_roots (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ)
    (e : FiniteCoefficients κ ρ) (v : P C.k C.K) (hv : v ∉ C.cut) :
    (C.dual c e).HasFrobeniusRootsAt v (C.localRoots κ ρ v) := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  have un (w : ClosureValuationSubring C.K) (hw : below w = v.val) (g : GK C.K)
      (hg : InertAt g w) : C.dualMatrix κ ρ g = 1 :=
    (C.adic c e).2.2.2 g trivial ⟨w,⟨RankOneTwistsMain.nt (hw ▸ v.2.2),
      by rw [hw]; exact mt (C.mem_cut v).mpr hv⟩,hg⟩
  refine ⟨fun w hw g hg => Units.ext (un w hw g hg),fun w hw g hg => ?_⟩
  exact congrArg Polynomial.roots (auxCountIdentity hB (C.adic c e).1 un
    ⟨w,hw,hg⟩ (CongruenceComparison.fx hB v))

variable (ρ) in
def Pure : Prop :=
  ∀ w : ClosureValuationSubring C.K, IsPlaceOff C.Z w →
    ∀ g, FrobAt g w → PureAt ρ (C.map g)

theorem is_pure (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ)
    (e : FiniteCoefficients κ ρ) (pure : C.Pure ρ) :
    IsPureOffSet (C.dual c e) C.cut (C.localRoots κ ρ) κ.symm.toRingHom := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  refine ⟨C.some_cut,fun v hv => ⟨C.has_roots hp c e v hv,?_⟩⟩
  obtain ⟨w,hw,hg⟩ := CongruenceComparison.fx hB v
  have m := pure w ⟨RankOneTwistsMain.nt (hw ▸ v.2.2),
    by rw [hw]; exact mt (C.mem_cut v).mpr hv⟩ _ hg
  intro z hz
  simp only [localRoots,dualMatrix,inv_inv,Matrix.charpoly_transpose,matrixPlace.charpoly,
    (IsAlgClosed.splits _).roots_map] at hz
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
  change ‖κ.symm (κ y)‖ = 1
  rw [κ.symm_apply_apply]
  exact m y hy

theorem sn_local (tf : ProductFormulaTraceTheory.LFunctionRationality)
    (hp : ℓ ≠ p) (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (F : C.Constants) (n : ℕ) (hn : 1 ≤ n) :
    sn p ⊤ C.Z (fun g => (C.dualMatrix κ ρ g).trace) (F.r*n) =
      F.r * (C.localRoots κ ρ).sn (B2.sS C.cut) n := by
  have hB : IsFunctionFieldCharPrimeToEll ℓ p C.k C.K :=
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩
  obtain ⟨U,V,hV,h,h'⟩ := LocalFactorRoots.core tf hB F.size C.few C.puncture
    (C.adic c e) (A := C.localRoots κ ρ) (fun _ _ => rfl)
  have eq := h.2 (F.r*n) (Nat.mul_pos F.pos hn)
  rw [powerSum_rootMultiset F.pos hV,powerSum_rootMultiset F.pos h'.1,
    ite_eq_left (dvd_mul_right _ _),ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left n F.pos,← mul_sub,← h'.2 n hn] at eq
  refine eq.trans (congrArg ((F.r : L) * ·) ?_)
  apply finsum_congr
  intro x
  simp only [mS,C.mem_cut]

end AffineCurve
end CatLib.Frobenius.Gln
