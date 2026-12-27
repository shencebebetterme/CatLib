/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Basic
public import CatLib.CategoryTheory.Monoidal.FrobeniusTransformations

/-! # Equality and morphisms of opmonoidal monads -/

@[expose] public section
open CategoryTheory MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

namespace CatLib.Bimonad

/-- Extensionality for simultaneous transport of a monad and its bimonad structure.
Only the five pieces of data need to be compared. -/
theorem bundled_ext {S T : Monad C} (b : IsBimonad S) (c : IsBimonad T)
    (hf : S.toFunctor = T.toFunctor) (hu : HEq S.η.app T.η.app) (hm : HEq S.μ.app T.μ.app)
    (hd : HEq b.δ c.δ) (he : HEq b.η c.η) :
    (⟨S,b⟩ : Σ V : Monad C, IsBimonad V) = ⟨T,c⟩ := by
  obtain ⟨F, u, m, _⟩ := S
  obtain ⟨G, v, n, _⟩ := T
  change F = G at hf
  subst G
  have eu : u = v := NatTrans.ext (eq_of_heq hu)
  have em : m = n := NatTrans.ext (eq_of_heq hm)
  subst v n
  cases b with
  | @mk p =>
    cases c with
    | @mk q =>
      have e : p = q := by
        cases p
        cases q
        congr 1
        · exact eq_of_heq he
        · exact eq_of_heq hd
      subst q
      rfl

end CatLib.Bimonad

namespace CategoryTheory.Monad

/-- A map of opmonoidal monads preserves the counit and comultiplication.
The condition makes sense even before checking the laws of the two bimonads. -/
abbrev IsBimonadHom {T T' : Monad C} [T.toFunctor.OplaxMonoidal] [T'.toFunctor.OplaxMonoidal]
    (f : T ⟶ T') : Prop := CatLib.IsComonoidal f.toNatTrans

end CategoryTheory.Monad
