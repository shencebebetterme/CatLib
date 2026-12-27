/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:36:27 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.MonoidalEquivalence
public import CatLib.Models.TambaraYamagami.Realization
public import CatLib.FusionCategory.FusionMultiplicity.GaugeRecovery

/-! # Equivalence criterion for Tambara–Yamagami categories

The standard categories over the same field are linearly monoidally equivalent
exactly when their bicharacters are isometric and their scalars agree.
The equivalence need not preserve the chosen grading or the trivalent bases.
See Tambara and Yamagami, *Tensor Categories with Fusion Rules of Self-Duality
for Finite Abelian Groups* (1998).
-/

@[expose] public section

universe z
namespace CatLib.TambaraYamagami
open CategoryTheory FusionMultiplicity.Rules.Recoupling

variable {A B k : Type z} [AddCommGroup A] [AddCommGroup B] [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] [Field k] {χ : A → A → kˣ} {ψ : B → B → kˣ} {τ σ : k}
    [IsParameterPair χ τ] [IsParameterPair ψ σ]

/-- An arbitrary linear tensor equivalence recovers the parameter isometry.
It acts on simple lines by a permutation and on each trivalent basis by
a scalar. The entries detecting `χ` and `τ` are invariant under that gauge. -/
theorem nonempty_parameterIso_of_equivalence (e : Category χ τ ≌ Category ψ σ)
    [e.functor.Monoidal] [e.functor.Linear k] : Nonempty (ParameterIso χ τ ψ σ) := by
  obtain ⟨v, hv⟩ := exists_gauge e
  apply nonempty_parameterIso_iff_gauge.mpr
  refine ⟨labelMap e, v, ?_, hv⟩
  intro x y z
  exact (slots_card _ _ _).symm.trans ((slots_labelMap e x y z).trans (slots_card _ _ _))

/-- The classification up to linear strong monoidal equivalence of the
realized categories `TY(A,χ,τ)` and `TY(B,ψ,σ)`. No algebraic closure or
characteristic-zero assumption is required. -/
theorem equivalent_iff_parameterIso :
    (∃ e : Category χ τ ≌ Category ψ σ, Nonempty e.functor.Monoidal ∧ e.functor.Linear k) ↔
      Nonempty (ParameterIso χ τ ψ σ) := by
  constructor
  · rintro ⟨e, ⟨m⟩, l⟩
    exact nonempty_parameterIso_of_equivalence e
  · rintro ⟨f⟩
    exact equivalent_of_parameterIso f

/-- In unbundled form the criterion is `σ = τ` and
`ψ (f a) (f b) = χ a b` for some group isomorphism `f : A ≃+ B`. -/
theorem equivalent_iff :
    (∃ e : Category χ τ ≌ Category ψ σ, Nonempty e.functor.Monoidal ∧ e.functor.Linear k) ↔
      σ = τ ∧ ∃ f : A ≃+ B, ∀ a b, ψ (f a) (f b) = χ a b := by
  rw [equivalent_iff_parameterIso]
  exact ⟨fun ⟨f⟩ => ⟨f.map_scalar, f.equiv, f.map_pairing⟩,
    fun ⟨s, f, h⟩ => ⟨⟨f, h, s⟩⟩⟩

end CatLib.TambaraYamagami
