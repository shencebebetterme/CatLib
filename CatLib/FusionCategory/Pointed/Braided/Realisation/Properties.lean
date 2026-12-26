/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.PointedBraided.Realisation.
-/
module
public import CatLib.Algebra.QuadraticForm.MetricGroup
public import CatLib.GroupTheory.AbelianThreeCocycle.Lift
public import CatLib.FusionCategory.Pointed.Braided.Realisation
public import CatLib.FusionCategory.Pointed.Braided.Transport.Properties

@[expose] public section
open CatLib
/-! # The categories `Vec_G^(ω,c)` and quadratic forms -/

universe w v u v₁

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

open groupCohomology

/-- Every pre-metric group over an algebraically closed field is realised by a category
`Vec_G^(ω,c)`: a braided fusion category in which the one-dimensional objects form the group of
simple objects and braid with themselves by the values of the form. -/
theorem exists_braiding_self_eq_of_preMetricGroup {k : Type u} [Field k] [IsAlgClosed k]
    (P : PreMetricGroup.{v₁} kˣ) :
    ∃ ζ : AbelianThreeCocycle.cocycles (Multiplicative P.carrier) kˣ,
      AdmitsFusion k (VecG k (AbelianThreeCocycle.associator ζ)) ∧
      IsGroupOfSimples (fun g => single k (AbelianThreeCocycle.associator ζ) g) ∧
      ∀ g (X : VecG k (AbelianThreeCocycle.associator ζ)),
        Nonempty (X ≅ single k (AbelianThreeCocycle.associator ζ) g) →
        (β_ X X).hom = (((P.form g.toAdd).toMul : kˣ) : k) • 𝟙 (X ⊗ X) := by
  have : Finite (Multiplicative P.carrier) := inferInstanceAs (Finite P.carrier)
  obtain ⟨ω, c, h, hc⟩ := AbelianThreeCocycle.exists_laws_of_quadratic
    (fun x n hn => Units.exists_pow_eq_of_isAlgClosed x n hn)
    (fun a : Multiplicative P.carrier => (P.form a.toAdd).toMul)
    (fun a => congrArg Additive.toMul (P.form.map_neg a.toAdd))
    (fun a b d => by
      have hp := P.form.polar_add_left a.toAdd b.toAdd d.toAdd
      simp only [QuadraticMap.polar] at hp
      have hp := congrArg Additive.toMul hp
      simpa only [toAdd_mul, toMul_add, toMul_sub, div_div] using hp)
  exact ⟨⟨(ω, c), h⟩, inferInstance, isGroupOfSimples_single k _,
    fun g X ⟨e⟩ => (braiding_self_of_iso_single _ e).trans
      (congrArg (fun s : kˣ => (s : k) • 𝟙 (X ⊗ X)) (hc g))⟩

end VecG

end CatLib.TensorCategory
