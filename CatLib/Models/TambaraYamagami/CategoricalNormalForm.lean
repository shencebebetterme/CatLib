/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:27:45 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Classification
public import CatLib.Models.TambaraYamagami.Realization
public import CatLib.FusionCategory.FusionMultiplicity.Gauge

/-! # Monoidal normal form for Tambara–Yamagami recoupling categories

An arbitrary recoupling on the graded category determines an ordinary scalar
pentagon. Its gauge normalization acts on actual graded vector spaces by the
identity functor with a different tensor structure.
-/

@[expose] public section

universe z

namespace CatLib.TambaraYamagami
open CategoryTheory FusionMultiplicity Recoupling

variable {A k : Type z} [AddCommGroup A] [Fintype A] [DecidableEq A] [Field k]
  (D : (rules A).Recoupling k)

/-- Forget the unique slot in each of the two paths of a recoupling coefficient. -/
def coefficients : FSymbol (Label A) k :=
  fun a b c d x y => D.F a b c d (x, (), ()) (y, (), ())

/-- The row inverse `F Gᵀ = 1` supplies a nonzero entry on every left path.
The slot-indexed pentagon reduces to the sum over simple labels. -/
theorem coefficients_fusionSystem : IsFusionSystem (coefficients D) where
  supported a b c d x y hn := by
    have hs := D.supportF a b c d (x, (), ()) (y, (), ()) hn
    simpa only [Rules.leftValid, Rules.rightValid, Bool.and_eq_true, rules_allows, and_assoc] using hs
  row a b c d x hx hd := by
    have h := D.rows a b c d (x, (), ()) (x, (), ())
    by_contra! hz
    have z (y : Label A) : D.F a b c d (x, (), ()) (y, (), ()) = 0 := hz y
    simp [FusionMultiplicity.Path, Rules.leftValid, z, hx, hd] at h
  pentagon a b c d e x p z t _ _ _ _ _ _ := by
    simpa [coefficients, FusionMultiplicity.Path, Fintype.sum_prod_type] using
      (D.pentagon a b c d e x p z t () () () () () ()).symm

/-- The parameters of a recoupling with fixed labels are unique. The witness
`u` acts on the actual category through `IsGauge.equivalence`. -/
theorem recoupling_unique_parameters :
    ∃! p : (A → A → kˣ) × k, ∃ _hp : IsParameterPair p.1 p.2,
      ∃ u, D.IsGauge (recoupling p.1 p.2) u := by
  obtain ⟨p, ⟨hp, u, hu⟩, unique⟩ :=
    (isFusionSystem_iff_existsUnique _).mp (coefficients_fusionSystem D)
  refine ⟨p, ⟨hp, u, ?_⟩, ?_⟩
  · intro a b c d x y
    change fSymbol p.1 p.2 a b c d x.1 y.1 = _
    rw [← hu]
    rfl
  · rintro q ⟨hq, v, hv⟩
    apply unique
    refine ⟨hq, v, ?_⟩
    funext a b c d x y
    exact (hv a b c d (x, (), ()) (y, (), ())).symm

/-- Every recoupling category with these rules is linearly monoidally
equivalent to `Category χ τ`. The change preserves the underlying graded
spaces and hence every labeled simple line. -/
theorem categoricalNormalForm :
    ∃ (χ : A → A → kˣ) (τ : k) (_ : IsParameterPair χ τ)
      (E : D.Space ≌ Category χ τ),
      Nonempty E.functor.Monoidal ∧ E.functor.Linear k ∧
        ∀ a : Label A, E.functor.obj (GradedVec.line k a) = line χ τ a := by
  obtain ⟨p, ⟨hp, u, hu⟩, _⟩ := recoupling_unique_parameters D
  exact ⟨p.1, p.2, hp, hu.equivalence, ⟨inferInstance⟩, inferInstance, fun _ => rfl⟩

end CatLib.TambaraYamagami
