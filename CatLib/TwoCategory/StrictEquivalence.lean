/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Biequivalence
public import CatLib.TwoCategory.Classification.Action

@[expose] public section
/-!
# Strict 2-functors that are equivalences

Identities and composites of strict linear 2-functors that are equivalences are equivalences.

## Main results

* `CatLib.TwoCategory.LinearTwoFun.isEquivalence_id`: the identity 2-functor is an equivalence.
* `CatLib.TwoCategory.LinearTwoFun.IsEquivalence.comp`: equivalences compose.
-/

universe w u

open CategoryTheory Bicategory

namespace CatLib.TwoCategory.LinearTwoFun

variable {k : Type w} [Field k] {A B C : LinearTwoCat.{w, u} k} {f : A → B} {g : B → C}

/-- The strict and pseudofunctor tests use the same local functors and object map. -/
theorem isEquivalence_iff_isBiequivalence (Φ : LinearTwoFun A B f) :
    Φ.IsEquivalence ↔ IsBiequivalence Φ.toPseudofunctor :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.onHom, h.onObjects⟩⟩

/-- The criterion is independent of the particular comparison cells of the composite. -/
theorem comp_isEquivalence_iff (Φ : LinearTwoFun A B f) (Ψ : LinearTwoFun B C g) :
    (Φ.comp Ψ).IsEquivalence ↔ IsBiequivalence (Φ.toPseudofunctor.comp Ψ.toPseudofunctor) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.onHom, h.onObjects⟩⟩

/-- The identity 2-functor is an equivalence. -/
theorem isEquivalence_id (A : LinearTwoCat.{w, u} k) : (LinearTwoFun.id A).IsEquivalence :=
  let h := identity_isBiequivalence A.Obj
  ⟨h.onHom, h.onObjects⟩

/-- Equivalences compose. -/
theorem IsEquivalence.comp {Φ : LinearTwoFun A B f} {Ψ : LinearTwoFun B C g}
    (hΦ : Φ.IsEquivalence) (hΨ : Ψ.IsEquivalence) : (Φ.comp Ψ).IsEquivalence :=
  (comp_isEquivalence_iff Φ Ψ).mpr
    (((isEquivalence_iff_isBiequivalence Φ).mp hΦ).comp ((isEquivalence_iff_isBiequivalence Ψ).mp hΨ))

end CatLib.TwoCategory.LinearTwoFun
