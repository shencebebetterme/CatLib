/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:56:16 +08:00
-/
import integrations.gln.TowerResidues
import AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.Part03
import AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.FrobeniusOnTower

/-! # A single puncture on the geometric group of an open cover

Adapted from Vanishing₂.core and the tower arguments in constantterm/gln,
Apache 2.0. See LICENSES/gln/README.md. Retain the cyclic-cover residue
calculation. Omit just one geometric orbit above the selected place,
allowing other points over the same base value.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open HE B LocalFrobenius GeometricIndexFinite ComapCoprimePartFixed InvariantCharactersPart03
open Classical

variable {ℓ p : ℕ} [Fact ℓ.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {H : Subgroup (GK K)} {w : ClosureValuationSubring K}

/-- All inertia on the geometric group except at the orbit of w. -/
def otherInertia (H : Subgroup (GK K)) (w : ClosureValuationSubring K) : Set H :=
  {g | ∃ s : ClosureValuationSubring K, s ≠ ⊤ ∧ mk H s ≠ mk H w ∧ InertAt g.val s}

theorem curve_residues (hB : IsFunctionFieldCharPrimeToEll ℓ p ka K)
    (hH : IsOpenGaloisSubgroup₂ H) (hw : w ≠ ⊤) :
    ∃ t : GeometricGaloisSubgroup₇ p H, InertAt t.val w ∧
      FiniteResidues ℓ (otherInertia (GeometricGaloisSubgroup₇ p H) w) t := by
  let Δ := GeometricGaloisSubgroup₇ p H
  obtain ⟨Z,hZ,sub,bigS⟩ := big (H := Δ) hB (Set.finite_singleton (below w))
  obtain ⟨k,L,_,_,_,_,S,b,res,t₁,t₂,t₃,t₄,t₅,_,t₇,t₈,cr,sr,hr,unr,ker,_⟩ :=
    frobeniusOnTower_holds ℓ p ka K hB H Z hH hZ
  obtain ⟨_,large,del⟩ := bigS k L S b t₁ t₂ t₃ t₄ (fun x => (t₇ x).2) t₈
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have closed := isClosed_geometric_subgroup hB hH
  have : CompactSpace Δ := isCompact_iff_compactSpace.1 closed.isCompact
  have := isGalois_proLTower k L (Cl K) ℓ S
  let x := b.symm ⟨mk Δ w,on hw⟩
  have bx : (b x).1 = mk Δ w := congrArg Subtype.val (b.apply_symm_apply _)
  have hx : x ∈ S := (t₇ x).2.mpr (by rw [bx,ob]; exact sub rfl)
  let σ (V : HPlace k L) := if V = x then w else (b V).1.out
  have sx : σ x = w := by simp [σ]
  have rep (V) : mk Δ (σ V) = (b V).1 := by
    by_cases e : V = x
    · rw [e,sx,bx]
    simp only [σ,ite_eq_right e]
    exact Quot.out_eq _
  have val (V) (y : L) : algebraMap L (Cl K) y ∈ σ V ↔ y ∈ V.1 := by
    obtain ⟨g,hg,e⟩ := (mk_eq _).1 (rep V)
    rw [← (t₇ V).1,← e,ValuationSubring.mem_comap,mem_act,
      ((t₅ _).2 ⟨y,rfl⟩).2 _ (inv_mem hg)]
  have nt (V) : σ V ≠ ⊤ := fun e => V.2.2 (eq_top_iff.2 fun y _ => (val V y).1 (e ▸ trivial))
  let W : HPlace k L → towerPlace k L (Cl K) ℓ S := fun V =>
    ⟨(σ V).comap (twT k L (Cl K) ℓ S).val.toRingHom,
      fun h => V.2.2 (eq_top_iff.2 fun y _ =>
        (val V y).1 (h.ge (ValuationSubring.mem_top (algebraMap L _ y)))),
      fun a => (val V _).2 (V.2.1 a)⟩
  obtain ⟨U,j,e,fin,de,c⟩ := tower_residues hx (del x) large.2.2.2.2.2.2.2 W
    (fun V => ValuationSubring.ext _ _ (val V))
  let r := j.symm.toMulEquiv.toMonoidHom.comp res
  have onto : Function.Surjective r := j.symm.surjective.comp sr
  have lifts (V) (a : U.E) (m : j a ∈ twStab (W V)) :
      ∃ t : Δ, r t = a ∧ InertAt t.val (σ V) := by
    obtain ⟨t,q,z⟩ := InvariantCharactersPart03.lift closed _ t₅ res sr hr (σ V) (j a) m
    exact ⟨t,(congrArg j.symm q).trans (j.symm_apply_apply _),
      (in_iff hB (nt V)).2 ⟨z,actsAsFrobeniusPow_zero_of_geometric t.2⟩⟩
  obtain ⟨t,rt,it⟩ := lifts x U.de (de.ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
  rw [sx] at it
  refine ⟨t,it,?_⟩
  suffices q : ResidueQuotient ℓ (otherInertia Δ w) (range U.c) r from
    q.pull onto (rt.symm ▸ fin)
  refine ⟨j.symm.continuous.comp cr,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨V,rfl⟩ := e.surjective i
    obtain ⟨g,q,m⟩ := lifts V.val (U.c (e V))
      ((c V).ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
    refine ⟨g,⟨σ V.val,nt _,?_,m⟩,q⟩
    rw [rep,← bx]
    exact fun a => V.2.2 (b.injective (Subtype.ext a))
  · intro N norm cl inc g hg
    obtain ⟨u,u₁,u₂,m⟩ := hg
    by_cases uz : below u ∈ Z
    swap
    · have z := unr g ⟨u,⟨u₁,uz⟩,m⟩
      change j.symm (res g) ∈ N
      rw [z,map_one]
      exact N.one_mem
    obtain ⟨V,hV⟩ := b.surjective ⟨mk Δ u,on u₁⟩
    have mV : V ∈ S \ {x} :=
      ⟨(t₇ _).2.mpr (by rw [hV,ob]; exact uz),
      fun h => u₂ ((congrArg Subtype.val hV).symm.trans (by rw [show V = x from h,bx]))⟩
    obtain ⟨a,ha,ea⟩ := (eqv Δ).trans ((mk_eq _).1 (congrArg Subtype.val hV).symm)
      ((mk_eq' _).1 (rep V))
    let y : Δ := ⟨a,ha⟩
    have st : act (y*g*y⁻¹).val (σ V) = σ V := by
      change act (a*g.val*a⁻¹) (σ V) = σ V
      rw [← ea,act_mul,act_inv,act_mul,act_iff.2 m.1]
    have l : res (y*g*y⁻¹) ∈ twStab (W V) := fun z => by
      have b := act_iff.1 st z.1
      rw [← hr] at b
      exact b
    rw [c ⟨V,mV⟩] at l
    have le : (Subgroup.zpowers (j (U.c (e ⟨V,mV⟩)))).topologicalClosure ≤
        N.comap j.symm.toMulEquiv.toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr ?_)
        (cl.preimage j.symm.continuous)
      change j.symm (j _) ∈ N
      rw [j.symm_apply_apply]
      exact inc (mem_range_self _)
    have yN : r (y*g*y⁻¹) ∈ N := le l
    rw [map_mul,map_mul,map_inv] at yN
    have hin := norm.conj_mem _ yN (r y)⁻¹
    rwa [inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at hin
  intro F _ _ p₁ f o k
  obtain ⟨f',o',h⟩ := desc res cr sr f o (kr ker p₁ f o (by
    rintro g ⟨u,⟨u₁,u₂⟩,m⟩
    refine k g ⟨u,u₁,fun h => u₂ ?_,m⟩
    rw [← ob (H := Δ) u,h,ob]
    exact sub rfl))
  refine ⟨f'.comp j.toMulEquiv.toMonoidHom,o'.preimage j.continuous,?_⟩
  rw [← h]
  apply MonoidHom.ext
  intro g
  exact congrArg f' (j.apply_symm_apply (res g))

open Lean in
run_cmd do
  for name in [``curve_residues] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
