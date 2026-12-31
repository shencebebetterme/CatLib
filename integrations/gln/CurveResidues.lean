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

theorem marked_curve (hB : IsFunctionFieldCharPrimeToEll ℓ p ka K)
    (hH : IsOpenGaloisSubgroup₂ H) (hw : w ≠ ⊤)
    {Z₀ : ValuationSubringSet K} (few : Z₀.Finite) :
    ∃ Z : ValuationSubringSet K, Z.Finite ∧ Z₀ ⊆ Z ∧ below w ∈ Z ∧
    ∃ t : GeometricGaloisSubgroup₇ p H, InertAt t.val w ∧
      MarkedResidues ℓ {g | g.val ∈ InertiaOff₂ Z}
        (otherInertia (GeometricGaloisSubgroup₇ p H) w) t ∧
      FiniteResidues ℓ (otherInertia (GeometricGaloisSubgroup₇ p H) w) t := by
  let Δ := GeometricGaloisSubgroup₇ p H
  obtain ⟨Z,hZ,sub,bigS⟩ := big (H := Δ) hB (few.insert (below w))
  have hwZ : below w ∈ Z := sub (Set.mem_insert _ _)
  obtain ⟨k,L,_,_,_,_,S,b,res,t₁,t₂,t₃,t₄,t₅,_,t₇,t₈,cr,sr,hr,unr,ker,_⟩ :=
    frobeniusOnTower_holds ℓ p ka K hB H Z hH hZ
  obtain ⟨_,large,del⟩ := bigS k L S b t₁ t₂ t₃ t₄ (fun x => (t₇ x).2) t₈
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have closed := isClosed_geometric_subgroup hB hH
  have : CompactSpace Δ := isCompact_iff_compactSpace.1 closed.isCompact
  have := isGalois_proLTower k L (Cl K) ℓ S
  let x := b.symm ⟨mk Δ w,on hw⟩
  have bx : (b x).1 = mk Δ w := congrArg Subtype.val (b.apply_symm_apply _)
  have hx : x ∈ S := (t₇ x).2.mpr (by rw [bx,ob]; exact hwZ)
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
  obtain ⟨U,j,e,fin,de,c⟩ := marked_tower hx (del x) large.2.2.2.2.2.2.2 W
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
  let D := {g : Δ | g.val ∈ InertiaOff₂ Z}
  have inc : D ⊆ otherInertia Δ w := by
    rintro g ⟨u,⟨u₁,u₂⟩,m⟩
    refine ⟨u,u₁,fun h => u₂ ?_,m⟩
    rw [← ob (H := Δ) u,h,ob]
    exact hwZ
  have q : ResidueQuotient ℓ D ∅ r := by
    refine ⟨j.symm.continuous.comp cr,empty_subset _,?_,?_⟩
    · intro N _ _ _ g hg
      change j.symm (res g) ∈ N
      rw [unr g hg,map_one]
      exact N.one_mem
    intro F _ _ p₁ f o k₁
    obtain ⟨f',o',h⟩ := desc res cr sr f o (kr ker p₁ f o (fun g m => k₁ g m))
    refine ⟨f'.comp j.toMulEquiv.toMonoidHom,o'.preimage j.continuous,?_⟩
    rw [← h]
    apply MonoidHom.ext
    intro g
    exact congrArg f' (j.apply_symm_apply (res g))
  have lift (i : Fin U.r) : ∃ g ∈ otherInertia Δ w, r g = U.c i := by
    obtain ⟨V,rfl⟩ := e.surjective i
    obtain ⟨g,l,m⟩ := lifts V.val (U.c (e V))
      ((c V).ge (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
    refine ⟨g,⟨σ V.val,nt _,?_,m⟩,l⟩
    rw [rep,← bx]
    exact fun a => V.2.2 (b.injective (Subtype.ext a))
  have gen (g) (hg : g ∈ otherInertia Δ w) :
      g ∈ D ∨ ∃ i y, r (y*g*y⁻¹) ∈ (Subgroup.zpowers (U.c i)).topologicalClosure := by
    obtain ⟨u,u₁,u₂,m⟩ := hg
    by_cases uz : below u ∈ Z
    swap
    · exact .inl ⟨u,⟨u₁,uz⟩,m⟩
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
    let N := (Subgroup.zpowers (U.c (e ⟨V,mV⟩))).topologicalClosure
    have le : (Subgroup.zpowers (j (U.c (e ⟨V,mV⟩)))).topologicalClosure ≤
        N.comap j.symm.toMulEquiv.toMonoidHom := by
      refine Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr ?_)
        ((Subgroup.isClosed_topologicalClosure _).preimage j.symm.continuous)
      change j.symm (j _) ∈ N
      rw [j.symm_apply_apply]
      exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
    exact .inr ⟨_,y,le l⟩
  obtain ⟨⟨n,x',fr⟩,sum,f⟩ := fin
  rw [← rt] at sum f
  refine ⟨Z,hZ,fun _ m => sub (.inr m),hwZ,t,it,?_,?_⟩
  · choose a ha eq using lift
    refine q.pull_marks onto inc eq ?_ ?_ fr sum f
    · rintro _ ⟨i,rfl⟩
      exact ha i
    intro g m
    rcases gen _ m with v|⟨i,y,l⟩
    · exact .inl v
    exact .inr ⟨i,q.generated (b := y) (by rwa [eq])⟩
  suffices v : ResidueQuotient ℓ (otherInertia Δ w) (range U.c) r from v.pull onto f
  refine ⟨q.cont,?_,?_,fun F _ _ hf u o k₁ => q.descent _ hf u o (fun g m => k₁ g (inc m))⟩
  · rintro _ ⟨i,rfl⟩
    exact lift i
  intro N norm cl subN g hg
  rcases gen _ hg with v|⟨i,y,l⟩
  · exact q.inertia N norm cl (empty_subset _) g v
  have yN : r (y*g*y⁻¹) ∈ N := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr (subN (mem_range_self i))) cl l
  rw [map_mul,map_mul,map_inv] at yN
  have hin := norm.conj_mem _ yN (r y)⁻¹
  rwa [inv_inv,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] at hin

theorem curve_residues (hB : IsFunctionFieldCharPrimeToEll ℓ p ka K)
    (hH : IsOpenGaloisSubgroup₂ H) (hw : w ≠ ⊤) :
    ∃ t : GeometricGaloisSubgroup₇ p H, InertAt t.val w ∧
      FiniteResidues ℓ (otherInertia (GeometricGaloisSubgroup₇ p H) w) t := by
  obtain ⟨_,_,_,_,t,it,_,q⟩ := marked_curve hB hH hw Set.finite_empty
  exact ⟨t,it,q⟩

open Lean in
run_cmd do
  for name in [``marked_curve, ``curve_residues] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
