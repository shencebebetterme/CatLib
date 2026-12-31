/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:53:35 +08:00
-/
import CatLib.FusionCategory.Frobenius.CyclicCup
import AnabelianGeometry.Foundations.FundamentalGroups.InvariantCharacters.FrobeniusFixedCharacters
import Lean.Util.CollectAxioms

/-! # The scalar residue relation and its cyclic covers

Use the tower datum of gln with one distinguished puncture.
After killing the other inertia generators, each meridian splits
completely over a cyclic cover. The residue sum theorem realizes
opposite values at the two chosen lifts of the distinguished point.

The choice of representatives at level one follows
FrobeniusFixedCharacters.chr in constantterm/gln (Apache 2.0).
See LICENSES/gln/README.md.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Multiplicative Classical

variable {ℓ : ℕ} {U : SdDatum ℓ}

theorem tower_relation (h : sdRes U) (n : ℕ) (f : U.E →* Multiplicative (ZMod (ℓ^n)))
    (o : IsOpen (f.ker : Set U.E)) :
    toAdd (f U.de) + ∑ i, toAdd (f (U.c i)) = 0 := by
  let e : Option (Fin U.r) ↪ Option (Fin U.r) × U.E :=
    ⟨fun i => (i,1),fun _ _ e => congrArg Prod.fst e⟩
  have m : sdReps (sdGen U) ⊤ (Finset.univ.map e) := by
    refine ⟨fun x => ⟨e x.1,by simp,rfl,x.2,trivial,1,one_mem _,by simp [e]⟩,?_⟩
    simp only [Finset.mem_map]
    rintro _ ⟨i,_,rfl⟩ _ ⟨j,_,rfl⟩ l
    exact congrArg e l.1
  have s := (h n _ isOpen_univ _ m).1 (f.comp (Subgroup.subtype _))
    (o.preimage continuous_subtype_val)
  have ev (a : U.E) : sdEval ⊤ (f.comp (Subgroup.subtype _)) (placeElement₂ ⊤ a 1) =
      toAdd (f a) := by
    rw [FrobeniusFixedCharacters.pl,sdEval,dite_eq_left (Subgroup.mem_top _)]
    rfl
  rw [Finset.sum_map,Fintype.sum_option] at s
  simpa only [e,Function.Embedding.coeFn_mk,ev,sdGen] using s

theorem tower_cyclic (h : sdRes U) : CyclicRelation ℓ (range U.c) U.de := by
  intro n f o k
  have s := tower_relation h n f o
  simp only [k _ (mem_range_self _),toAdd_one,Finset.sum_const_zero,add_zero] at s
  exact congrArg ofAdd s

variable [Fact ℓ.Prime] (d : ModCharacter ℓ (range U.c)) (s : ZMod ℓ → U.E)
  (e : ∀ i, d.val (s i) = i)

def sheetRep (e : ∀ i, d.val (s i) = i) :
    (Option (Fin U.r) × ZMod ℓ) ↪ (Option (Fin U.r) × U.E) :=
  ⟨fun x => (x.1,s x.2),fun _ _ q => Prod.ext (congrArg (fun x : Option (Fin U.r) × U.E => x.1) q)
    (Function.LeftInverse.injective e (congrArg Prod.snd q))⟩

include e in
theorem sheet_reps (h : sdRes U) :
    sdReps (sdGen U) d.hom.ker (Finset.univ.map (sheetRep d s e)) := by
  have z (i : Option (Fin U.r)) : sdGen U i ∈ d.hom.ker := by
    change d.val (sdGen U i) = 0
    cases i with
    | none => exact d.zero (tower_cyclic h)
    | some i => exact d.kill _ (mem_range_self _)
  constructor
  · rintro ⟨i,g⟩
    refine ⟨sheetRep d s e (i,d.val g),by simp,rfl,g * (s (d.val g))⁻¹,?_,
      1,one_mem _,by simp [sheetRep]⟩
    change d.val (g * (s (d.val g))⁻¹) = 0
    rw [d.mul,d.inv,e,add_neg_cancel]
  simp only [Finset.mem_map]
  rintro _ ⟨⟨i,a⟩,_,rfl⟩ _ ⟨⟨j,b⟩,_,rfl⟩ ⟨ij,k,m,w,mw,q⟩
  have l : (Subgroup.zpowers (sdGen U i)).topologicalClosure ≤ d.hom.ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr (z i))
      (d.hom.ker.isClosed_of_isOpen d.open_ker)
  have r : d.val w = 0 := l mw
  change s b = k * s a * w at q
  have eq := congrArg d.val q
  rw [d.mul,d.mul,r,show d.val k = 0 from m,e,e,add_zero,zero_add] at eq
  exact congrArg (sheetRep d s e) (Prod.ext ij eq.symm)

include e in
theorem sheet_value (χ : d.hom.ker →* Multiplicative (ZMod ℓ))
    (g : U.E) (m : d.val g = 0) (i : ZMod ℓ) :
    sdEval d.hom.ker χ (placeElement₂ d.hom.ker g (s i)) =
      toAdd (χ (d.sheet s e g i)) := by
  have w : s i * g * (s i)⁻¹ ∈ d.hom.ker := by
    change d.val (s i * g * (s i)⁻¹) = 0
    rw [d.mul,d.mul,d.inv,m,add_zero,add_neg_cancel]
  have a : sInf {n : ℕ | 1 ≤ n ∧ s i * g^n * (s i)⁻¹ ∈ d.hom.ker} = 1 :=
    IsLeast.csInf_eq ⟨⟨le_rfl,by rwa [pow_one]⟩,fun _ h => h.1⟩
  rw [placeElement₂,a,pow_one,sdEval,dite_eq_left w]
  apply congrArg (fun x => toAdd (χ x))
  exact Subtype.ext (by simp [ModCharacter.sheet,m])

theorem tower_covers (h : sdRes U) : CoverResidues ℓ (range U.c) U.de := by
  intro d s e
  have k := (h 1 _ d.open_ker _ (sheet_reps d s e h)).2
  rw [pow_one] at k
  let v (i : ZMod ℓ) := (if i = 0 then 1 else 0 : ZMod ℓ) - (if i = 1 then 1 else 0)
  let f (p : Option (Fin U.r) × U.E) := p.1.elim (v (d.val p.2)) (fun _ => 0)
  obtain ⟨χ,o,q⟩ := k f (by
    rw [Finset.sum_map,Fintype.sum_prod_type,Fintype.sum_option]
    simp [sheetRep,f,e,v,Finset.sum_sub_distrib])
  refine ⟨χ,o,?_,?_⟩
  · rintro _ ⟨j,rfl⟩ i
    have b := q (sheetRep d s e (some j,i)) (by simp)
    change sdEval _ χ (placeElement₂ _ (U.c j) (s i)) = 0 at b
    rw [sheet_value d s e χ _ (d.kill _ (mem_range_self _))] at b
    exact congrArg ofAdd b
  intro i
  have b := q (sheetRep d s e (none,i)) (by simp)
  change sdEval _ χ (placeElement₂ _ U.de (s i)) = v (d.val (s i)) at b
  rw [sheet_value d s e χ _ (d.zero (tower_cyclic h)),e] at b
  exact b

open Lean in
run_cmd do
  for name in [``tower_relation, ``tower_cyclic, ``tower_covers] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
