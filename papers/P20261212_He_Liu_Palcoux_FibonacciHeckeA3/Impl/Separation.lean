/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Classification

/-! # Based rings of arbitrary representatives in the Morita class -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Classification
open CategoryTheory SemisimpleModuleModel
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {C : Type} [Category.{0} C] [FusionCategory ℂ C]
  {D E : FusionModel.{0,0,0} ℂ}

private theorem rename (eq : D.tensorClass = E.tensorClass) :
    ∃ f : SimpleClass D.carrier ≃ SimpleClass E.carrier, ∀ i j k,
      fusionMultiplicity ℂ i.rep j.rep k.rep = fusionMultiplicity ℂ (f i).rep (f j).rep (f k).rep := by
  obtain ⟨F,lin,⟨mon⟩⟩ := FusionModel.tensorClass_eq.mp eq
  let : F.functor.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨SimpleClass.equivOfEquivalence F,fun i j k => ?_⟩
  let a := SimpleClass.mapRepIso F.functor
  exact ((fusionMultiplicity_congr ℂ (a i) (a j) (a k)).trans
      (fusionMultiplicity_map ℂ F.functor i.rep j.rep k.rep)).symm

private theorem partner_of_mem (d : D.tensorClass ∈ moritaClass ℂ C) :
    ∃ M : SemisimpleModuleModel.{0} ℂ C, M.partner.tensorClass = D.tensorClass := by
  rw [← range_dualClass] at d
  obtain ⟨x,h⟩ := d
  induction x using Quotient.inductionOn with
  | _ M => exact ⟨M,h⟩

/-- Based-ring separation applies to all representatives of the classes,
including those presented independently of a module category. -/
theorem based_iff (a : Classification C)
    (d : D.tensorClass ∈ moritaClass ℂ C) (e : E.tensorClass ∈ moritaClass ℂ C) :
    (∃ f : SimpleClass D.carrier ≃ SimpleClass E.carrier, ∀ i j k,
      fusionMultiplicity ℂ i.rep j.rep k.rep = fusionMultiplicity ℂ (f i).rep (f j).rep (f k).rep) ↔
      ∃ F : D.carrier ≌ E.carrier, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal := by
  rw [← FusionModel.tensorClass_eq]
  refine ⟨?_,rename⟩
  rintro ⟨f,h⟩
  obtain ⟨M,r⟩ := partner_of_mem d
  obtain ⟨N,s⟩ := partner_of_mem e
  obtain ⟨g,b⟩ := rename r
  obtain ⟨k,c⟩ := rename s.symm
  refine r.symm.trans ((a.separated M N (g.trans (f.trans k)) ?_).trans s)
  intro i j l
  exact (b i j l).trans ((h _ _ _).trans (c _ _ _))

end CatLib.MoritaClassification.Classification
