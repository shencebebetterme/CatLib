/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:37:30 +08:00
-/
import CatLib.Models.TambaraYamagami.EquivalenceCriterion
import CatLib.Models.TambaraYamagami.Cyclic
import CatLib.FusionCategory.FusionMultiplicity.Gauge

/-! Test the criterion on an arbitrary tensor equivalence and on the two
signs over `ZMod 2`. The signs give inequivalent categories with identical
fusion rules. -/

noncomputable section
open CatLib CatLib.TambaraYamagami CategoryTheory

namespace Tests.TambaraYamagamiEquivalence

variable {A B k : Type} [AddCommGroup A] [AddCommGroup B] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] [Field k] {χ : A → A → kˣ} {ψ : B → B → kˣ} {τ σ : k}
    [IsParameterPair χ τ] [IsParameterPair ψ σ]

example (f : ParameterIso χ τ ψ σ) (a : A) :
    f.equivalence.functor.obj (line χ τ (.grp a)) ≅ line ψ σ (.grp (f.equiv a)) :=
  f.equivalenceLine (.grp a)

example (f : ParameterIso χ τ ψ σ) : f.equivalence.functor.Monoidal := inferInstance

example (e : TambaraYamagami.Category χ τ ≌ TambaraYamagami.Category ψ σ)
    [e.functor.Monoidal] [e.functor.Linear k] :
    σ = τ ∧ ∃ f : A ≃+ B, ∀ a b, ψ (f a) (f b) = χ a b :=
  TambaraYamagami.equivalent_iff.mp ⟨e, ⟨inferInstance⟩, inferInstance⟩

abbrev C (ε : ℤˣ) := TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε)

example : ¬ ∃ e : C 1 ≌ C (-1), Nonempty e.functor.Monoidal ∧ e.functor.Linear ℂ := by
  intro he
  exact satisfiesPentagon_zmod2_both_signs.2.2 (TambaraYamagami.equivalent_iff.mp he).1.symm

#print axioms CatLib.FusionMultiplicity.Rules.Recoupling.IsGauge.equivalence_monoidal
#print axioms CatLib.FusionMultiplicity.Rules.Recoupling.exists_gauge
#print axioms CatLib.TambaraYamagami.nonempty_parameterIso_iff_relabel
#print axioms CatLib.TambaraYamagami.ParameterIso.equivalence_monoidal
#print axioms CatLib.TambaraYamagami.equivalent_iff_parameterIso
#print axioms CatLib.TambaraYamagami.equivalent_iff

end Tests.TambaraYamagamiEquivalence
