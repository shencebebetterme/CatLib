/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:46:22 +08:00
-/
import integrations.gln.OpenCompanions
import integrations.gln.BoundaryWeights
import CatLib.FusionCategory.Frobenius.ArithmeticKernel
import AnabelianGeometry.Foundations.Valuations.TameInertia.FrobeniusRelation
import AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.Cusps.InertiaLemmas

/-! # Local Frobenius on a curve transverse to a disk divisor

A single puncture gives both the inertia test for descent and the
boundary point for cohomology. The conjugator in the meridian power
law is obtained from a lift of Frobenius at that puncture.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion Set PadicSections PadicSections.G
open HE HR FunctionFieldLanglands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {G B : Type} [Group G] [Group B] [TopologicalSpace B]
  [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
  {φ : B ≃ₜ* B} {A : ArithmeticAction φ} {p ℓ t q e r : ℕ} {S : Set G}

/-- The wild defect lies in the geometric group. That group is
prime to t even though the arithmetic group need not be. -/
theorem wild_defect [Fact t.Prime] {k K : Type} [Field k] [Finite k] [CharP k t]
    [Field K] [Algebra k K] (global : PadicSections.B.IsFunField k K) (away : Away t B)
    {f : GK K →* A.Total} (c : Continuous f)
    {w : ValuationSubring (Cl K)} (nt : w ≠ ⊤) {a : GK K} (h : IsWildInertia a w)
    (m : A.right (f a) = 1) : f a = 1 := by
  have : CharP K t := charP_of_injective_algebraMap (algebraMap k K).injective t
  have prim : Primary t (f a) := by
    apply (primary_iff _).mpr
    intro H
    obtain ⟨n,hn⟩ := AffineCurveCorrespondences.WildInertiaFrobenius.wildPro t global w nt a h
      (f ⁻¹' (H : Set A.Total)) ((H.isOpen.preimage c).mem_nhds (show f 1 ∈ H by simp))
    exact ⟨n,by rw [← map_pow]; exact hn⟩
  obtain ⟨z,hz⟩ := (show f a ∈ A.embed.range from by rw [← A.ker_right]; exact m)
  rw [← hz] at prim ⊢
  have k := (A.continuous_left.tendsto 1).comp prim
  have u : Primary t z := by
    unfold Primary
    simpa only [Function.comp_def,← map_pow] using! k
  rw [away _ u,map_one]

theorem tame_frobenius [Fact t.Prime] {k K : Type} [Field k] [Finite k] [CharP k t]
    [Field K] [Algebra k K] (global : PadicSections.B.IsFunField k K) (away : Away t B)
    {f : GK K →* A.Total} (c : Continuous f) {w : ValuationSubring (Cl K)} (nt : w ≠ ⊤)
    {g h : GK K} (hg : FrobAt g w) (hh : InertAt h w) (m : A.right (f h) = 1)
    (size : Nat.card (IsLocalRing.ResidueField (below w)) = q) :
    f g * f h * (f g)⁻¹ = f h ^ q := by
  have z := isWildInertia_pow_inv_mul_frobenius_conj hh.1 hh.2 hg.1 hg.2
  rw [size] at z
  have u := wild_defect (A := A) global away c nt z (by simp [map_mul,map_inv,map_pow,m])
  rwa [map_mul,map_inv,map_pow,map_mul,map_mul,map_inv,inv_mul_eq_one,eq_comm] at u

variable {M : MarkedFrobenius S r t} {T : M.OpenAction e} {U : M.QuotientAction e}
  {Z : FrobeniusPoints T.Total} {x : primeCompletion G t}

/-- A rational branch carrying the given meridian. The residue field
has the same size as the one used in the arithmetic action. -/
def DiskCurve (M : MarkedFrobenius S r t) (T : M.OpenAction e) (U : M.QuotientAction e)
    (Z : FrobeniusPoints T.Total) (p ℓ : ℕ) (x : primeCompletion G t) : Prop :=
  ∃ (C : PuncturedTest (M.push T U) Z.forward p ℓ) (v : P C.k C.K)
    (w : ValuationSubring (Cl C.K)) (g h : GK C.K),
    CharP C.k t ∧ below w = v.val ∧ Nat.card (IsLocalRing.ResidueField (below w)) = t^e ∧
    FrobAt g w ∧ InertAt h w ∧ T.right (C.map g) = External.Companion.frobenius ∧
    C.map h = T.embed x

theorem DiskCurve.inertia (d : DiskCurve M T U Z p ℓ x) :
    SeenInertia (M.push T U) Z.forward p ℓ (T.embed x) := by
  obtain ⟨C,v,w,_,h,_,s,_,_,u,_,e⟩ := d
  exact ⟨C,v,h,⟨w,s,u⟩,e ▸ IsConj.refl _⟩

theorem PuncturedTest.boundary {H J : Type} [Group H] [Group J]
    [TopologicalSpace H] [TopologicalSpace J] {j : H →* J} {D : Set H}
    (C : PuncturedTest j D p ℓ) [CharP C.k t] (c : Continuous j)
    (v : P C.k C.K) {g : GK C.K} (hg : g ∈ (places C.k C.K).frobenius v) :
    BoundaryPoint t (j '' D) (j (C.map g)) := by
  by_cases m : v ∈ C.cut
  · obtain ⟨r,hr,k⟩ := C.orders
    refine BoundaryPoint.curve (X := j '' D) (p := t) C.global (j.comp C.map) (c.comp C.cont) C.cut ?_
      (fun a ha z hz => .direct ⟨_,C.images a ha z hz,rfl⟩) hr (k _ m) hg
    intro a ha z hz
    rw [MonoidHom.comp_apply,C.outside _ ha _ hz,map_one]
  exact .direct ⟨_,C.images v m g hg,rfl⟩

theorem DiskCurve.boundary [Fact t.Prime] (d : DiskCurve M T U Z p ℓ x) :
    ∃ b, frobeniusPower M.openAction e x = b*x^(t^e)*b⁻¹ ∧
      BoundaryPoint t (projectPoints Z (M.push T U)).forward
        ((U.embed (M.projection b))⁻¹ * U.lift)⁻¹ := by
  obtain ⟨C,v,w,g,h,char,s,size,fr,inn,rt,eq⟩ := d
  have nt : w ≠ ⊤ := by
    rintro rfl
    exact v.2.2 (s.symm.trans below_top_eq_top)
  have tame := tame_frobenius (A := T) C.global (primeToGroup_away (Fact.out : t.Prime))
    C.cont nt fr inn (by rw [eq]; rfl) size
  let b := (T.left (C.map g))⁻¹
  have rel : T.embed b * C.map g = T.lift := by
    have z : C.map g = T.embed (T.left (C.map g)) * T.lift := by
      conv_rhs => unfold ArithmeticAction.lift; rw [← rt]
      exact (SemidirectProduct.inl_left_mul_inr_right _).symm
    rw [z]
    exact by rw [show T.embed b = (T.embed (T.left (C.map g)))⁻¹ from map_inv _ _,
      inv_mul_cancel_left]
  refine ⟨b,?_,?_⟩
  · apply T.inclusion.injective
    rw [T.conjugate,← rel,mul_inv_rev,map_mul,map_mul,map_inv T.embed b,map_pow]
    rw [eq] at tame
    rw [← tame]
    simp only [mul_assoc]
  have z := C.boundary (t := t) (T.induced_continuous U _ _) v
    (g := g⁻¹) ⟨w,s,g,fr,rfl⟩
  change BoundaryPoint t (M.push T U '' Z.forward) (M.push T U (C.map (g⁻¹))) at z
  rw [map_inv,map_inv] at z
  have a : M.push T U (C.map g) = (U.embed (M.projection b))⁻¹ * U.lift := by
    rw [← M.push_lift,← rel,map_mul]
    change _ = _ * (U.embed (M.projection b) * _)
    rw [inv_mul_cancel_left]
  rw [a] at z
  exact z

open Lean in
run_cmd do
  for name in [``wild_defect, ``tame_frobenius, ``DiskCurve.inertia,
      ``PuncturedTest.boundary, ``DiskCurve.boundary] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
