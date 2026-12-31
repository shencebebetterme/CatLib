/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 02:54:51 +08:00
-/
import integrations.gln.SectionResidues
import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedQuotient

/-! # A free pro-ℓ tower with a distinguished inertia generator

Adapted from FrobeniusFixedCharacters.bas in constantterm/gln,
Apache 2.0. See LICENSES/gln/README.md. We keep the residue data
and choose the place over the distinguished puncture as well.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open FunctionFieldLanglands ProductFormulaTraceTheory
open Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open B Classical Multiplicative

variable {ℓ : ℕ} [Fact ℓ.Prime]

def MarkedDatum (U : SdDatum ℓ) : Prop :=
  (∃ n, ∃ x : Fin n → U.E, FreeAt ℓ ∅ (Sum.elim U.c x)) ∧
  SumRelation ℓ ∅ U.c U.de ∧ FiniteResidues ℓ (range U.c) U.de

theorem marked_of_datum (U : SdDatum ℓ) (h : sdRes U) {d : ℕ}
    {v : Fin d → U.E} (fre : CgFreeOn ℓ v) : MarkedDatum U := by
  obtain ⟨r,x,k⟩ := BoundedKernel.ext (l := ℓ) U.proL fre U.c (FrobeniusFixedCharacters.chr U h)
  have a : FreeAt ℓ ∅ (Sum.elim U.c x) := k
  refine ⟨⟨r,x,a⟩,?_,⟨r,x,a.remove⟩,tower_cyclic h,tower_covers h⟩
  intro d
  have s := tower_relation h 1
  rw [pow_one] at s
  exact s d.hom d.open_ker

theorem finite_of_datum (U : SdDatum ℓ) (h : sdRes U) {d : ℕ}
    {v : Fin d → U.E} (fre : CgFreeOn ℓ v) : FiniteResidues ℓ (range U.c) U.de :=
  (marked_of_datum U h fre).2.2

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem marked_tower {S : Set (HPlace k L)} {x : HPlace k L} (hx : x ∈ S)
    (hT : twTowHyp k L A ℓ (S \ {x})) (hS : twHypS S)
    (W : HPlace k L → towerPlace k L A ℓ S)
    (hW : ∀ V, (W V).1.comap (algebraMap L _) = V.1) :
    ∃ (U : SdDatum ℓ) (j : U.E ≃ₜ* towerGaloisGroup₂ k L A ℓ S)
      (e : ↥(S \ {x}) ≃ Fin U.r), MarkedDatum U ∧
      twStab (W x) = (Subgroup.zpowers (j U.de)).topologicalClosure ∧
      ∀ V : ↥(S \ {x}), twStab (W V.1) =
        (Subgroup.zpowers (j (U.c (e V)))).topologicalClosure := by
  have s : insert x (S \ {x}) = S := by simp [hx]
  have m : x ∉ S \ {x} := by simp
  generalize S \ {x} = S₀ at *
  subst s
  have := hT.1
  have : Fintype S₀ := hT.2.2.2.2.2.2.2.1.fintype
  obtain ⟨z,hz⟩ := exists_compatible_primitive_roots (k := k) hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.1
  let e := Fintype.equivFin S₀
  obtain ⟨U,j,r,_,_,_,_,de,c,_,_,res,_⟩ := twDatumC_final k L A ℓ S₀ x hT m z hz
    (W x) (hW x) _ (fun i => W (e.symm i).1)
    (fun i => ⟨_,(e.symm i).2,hW _⟩) fun V hV => ⟨e ⟨V,hV⟩,by simp [hW],fun i hi => by
      rw [← e.symm_apply_eq]
      exact Subtype.ext (Subtype.ext ((hW _).symm.trans hi))⟩
  obtain ⟨t₁,t₂,t₃,t₄,t₅,_,t₆,_⟩ := hT
  obtain ⟨_,d,y,hy⟩ := TraceFormulaFiniteLevelParts.galoisGroupFreeProL_holds
    k L A ℓ _ t₁ t₂ t₃ t₄ t₅ t₆ hS ⟨x,hx⟩
  refine ⟨U,j,e.trans (finCongr r.symm),marked_of_datum U res
    (FreeProLTransport.freeOn_transp j.symm hy),de,fun V => ?_⟩
  simpa using c (e V)

theorem tower_residues {S : Set (HPlace k L)} {x : HPlace k L} (hx : x ∈ S)
    (hT : twTowHyp k L A ℓ (S \ {x})) (hS : twHypS S)
    (W : HPlace k L → towerPlace k L A ℓ S)
    (hW : ∀ V, (W V).1.comap (algebraMap L _) = V.1) :
    ∃ (U : SdDatum ℓ) (j : U.E ≃ₜ* towerGaloisGroup₂ k L A ℓ S)
      (e : ↥(S \ {x}) ≃ Fin U.r), FiniteResidues ℓ (range U.c) U.de ∧
      twStab (W x) = (Subgroup.zpowers (j U.de)).topologicalClosure ∧
      ∀ V : ↥(S \ {x}), twStab (W V.1) =
        (Subgroup.zpowers (j (U.c (e V)))).topologicalClosure := by
  obtain ⟨U,j,e,f,de,c⟩ := marked_tower hx hT hS W hW
  exact ⟨U,j,e,f.2.2,de,c⟩

open Lean in
run_cmd do
  for name in [``marked_of_datum, ``marked_tower, ``finite_of_datum, ``tower_residues] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
