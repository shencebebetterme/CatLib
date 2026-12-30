/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:25:03 +08:00
-/
import integrations.gln.Slicing
import integrations.gln.Density
import CatLib.FusionCategory.Frobenius.FiniteCurveGluing

/-! # Irreducible systems on individual slices

Only the restriction of the given system has to be irreducible. The
monodromy of the open curve may have infinite inertia before passing to
the power quotient. We compare every power of geometric Frobenius at
every point of the curve away from the cut.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Module Rankin
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {H V : Type} [Group H] [TopologicalSpace H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {p ℓ q t : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
  {κ : ℂ ≃+* PadicAlgCl p} {ι : ℂ ≃+* PadicAlgCl ℓ}
  {X : FrobeniusPoints H} {ρ : Representation ℂ H V}

namespace Slice
variable (C : Slice X p q t)

def Unramified : Prop := ∀ v ∉ C.omitPlaces, (places C.k C.K).Unramified C.map v

def points : Set (GK C.K) :=
  {x | ∃ v ∉ C.omitPlaces, ∃ g ∈ (places C.k C.K).frobenius v,
    ∃ n : ℕ, 0 < n ∧ g^n = x}

theorem dense : Dense C.points := by
  have d : Dense {g : GK C.K | g⁻¹ ∈ C.points} :=
    dense_setOf_of_forall_frobAt C.global (C.omitPlaces : Set _) C.omitPlaces.finite_toSet
      fun v hv w hw g hg => ⟨v,hv,g⁻¹,⟨w,hw,g,hg,rfl⟩,1,one_pos,pow_one _⟩
  apply ((Homeomorph.inv (GK C.K)).surjective.denseRange.dense_image
    (Homeomorph.inv (GK C.K)).continuous d).mono
  rintro _ ⟨g,hg,rfl⟩
  exact hg

theorem images_forward (l : Listed X) (un : C.Unramified) :
    Set.MapsTo C.map C.points X.forward := by
  obtain ⟨L,e⟩ := l
  revert C
  rw [← e]
  intro T ht
  rintro _ ⟨v,hv,g,hg,n,hn,rfl⟩
  rw [map_pow]
  exact L.powers _ (T.image ht v hv g hg) n hn

abbrev curve (l : Listed X) (un : C.Unramified) : Curve X.forward := by
  have : CompactSpace (GK C.K) := absoluteGaloisCompact_holds C.K
  exact ⟨ProfiniteGrp.of (GK C.K),C.map,C.cont,C.points,C.dense,C.images_forward l un⟩

theorem through {n : ℕ} {x w : H} (l : Listed X) (un : C.Unramified)
    (hn : 0 < n) (h : C.Through n w) (e : IsConj w x) : (C.curve l un).ThroughClass x := by
  obtain ⟨v,g,hg,a⟩ := h
  have div := Nat.div_pos (Nat.le_of_dvd hn v.dvd) (Nat.pos_of_dvd_of_pos v.dvd hn)
  refine ⟨g ^ (n / v.v.deg),⟨v.v,mt LocalFactorRoots.mS.mpr v.mem,g,hg,_,div,rfl⟩,?_⟩
  change IsConj (C.map (g^_)) x
  rw [map_pow]
  exact a.trans e

/-- Use the irreducible companion itself. Its trace and the absolute
purity theorem will both be used before the gluing step. -/
theorem transfer (lc : LC) (l : Listed X) (un : C.Unramified)
    (hl : (ℓ : C.k) ≠ 0) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (c : PlaceContinuous κ.toRingHom ρ) (ir : (pull ρ C.map).IsIrreducible)
    (det : determinantFinite ρ) (ram : FiniteTame C.omitPlaces (adicMatrices κ (pull ρ C.map))) :
    (C.curve l un).SimpleLift ι.toRingHom ρ ∧
      ∀ a ∈ C.points, AbsolutelyPureAt ρ (C.map a) ∧ UnitsAt ι.toRingHom ρ (C.map a) := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GK C.K))
    (pull ρ C.map).asModule
  obtain ⟨σ,o,tame,mat⟩ := C.system c ir det ram
  obtain ⟨N,b,_,roots⟩ := companion_of_LC lc C.global C.hp hl σ o (κ.symm.trans ι).toRingHom
  obtain ⟨τ,t,h⟩ := representation_of_matrices (V := V) ι N.ρ N.cont
  have span : adicMatrices ι τ = N.ρ := MonoidHom.ext fun g => Units.ext (h g)
  have irr : τ.IsIrreducible := adicMatrices.irreducible ι (by rw [span]; exact b.2.2.1)
  have data (a) (ha : a ∈ C.points) :
      (ρ (C.map a)).charpoly = (τ a).charpoly ∧ AbsolutelyPureAt ρ (C.map a) := by
    obtain ⟨v,hv,_,⟨s,hs,g,hg,rfl⟩,m,hm,rfl⟩ := ha
    obtain ⟨U,x,y,z⟩ := roots v (tame.unr v hv)
    have r := x.2 s hs g hg
    rw [mat] at r
    have e := y.2 s hs g hg
    rw [← h,← r] at e
    have eq := matrixPlace.compare_roots κ ι (ρ (C.map g⁻¹)) (τ g⁻¹) e
    rw [map_pow C.map,map_pow ρ,map_pow τ]
    constructor
    · apply charpoly_of_powers
      intro k
      rw [← pow_mul,← pow_mul]
      exact powers_of_charpoly eq _
    apply AbsolutelyPureAt.pow _ hm
    intro u hu j
    have a := z (κ u) (by
      rw [← r]
      change κ u ∈ (matrixPlace V κ (ρ (C.map g⁻¹))).charpoly.roots
      rw [matrixPlace.charpoly,(IsAlgClosed.splits _).roots_map]
      exact Multiset.mem_map.mpr ⟨u,hu,rfl⟩) (j.toRingHom.comp κ.symm.toRingHom)
    change ‖j (κ.symm (κ u))‖ = 1 at a
    rwa [κ.symm_apply_apply] at a
  have : CompactSpace (GK C.K) := absoluteGaloisCompact_holds C.K
  refine ⟨⟨τ,t,irr,fun a ha => (character_of_charpoly
    (ρ := pull ρ C.map) (τ := τ) (x := a) (data a ha).1).symm⟩,
    fun a ha => ⟨(data a ha).2,?_⟩⟩
  intro z hz
  rw [(data a ha).1] at hz
  exact t.unitsAt a z hz

end Slice

end CatLib.Frobenius.Gln
