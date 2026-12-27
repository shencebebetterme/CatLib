/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Linear.Additive
public import CatLib.TwoCategory.Sums.Functor
/-
Duals of direct sums in linear Gray categories.
-/
public import CatLib.TwoCategory.Sums.Components
public import CatLib.CategoryTheory.Monoidal.DualOfSum
public import CatLib.TwoCategory.Classification.Gray.Classes

@[expose] public section
/-!
# Duals of direct sums

* `CatLib.HigherCategory.MultifusionClassification.isDualPair_sum`: the direct sum of duals is a dual of
  the direct sum.
-/

universe w u

open CategoryTheory Bicategory CatLib.TwoCategory StatementNotions HomotopyOneCategory Limits

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i : ι}

/-- **The direct sum of duals is a dual of the direct sum.** -/
theorem isDualPair_sum [IsLocallyAdditive (D.hom i i).Obj] {J : Type} [Fintype J]
    {x y : J → D.hom i i} {X Y : D.hom i i}
    (S : CatLib.TwoCategory.DirectSum x X) (T : CatLib.TwoCategory.DirectSum y Y)
    (h : ∀ s, D.IsDualPair (x s) (y s)) : D.IsDualPair X Y := by
  refine (isDualPair_iff D).2 ?_
  let M := monoidalClasses D i
  have P (s : J) := ((isDualPair_iff D).1 (h s)).some
  choose c hc using fun s => Quotient.exists_rep (P s).coevaluation'
  choose e he using fun s => Quotient.exists_rep (P s).evaluation'
  let L (a : D.hom i i) := (D.left (l := i) a).toPseudofunctor
  have hL (a b b' : D.hom i i) : ((L a).mapFunctor b b').Additive := ((D.left a).linear b b').1
  let S' := S.map (L Y) (hL Y)
  let T' := T.map (L X) (hL X)
  let coev s := (c s : D.unit i ⟶ D.tensor (x s) (y s)) ≫
    ((D.right (y s)).map _ _).obj (S.ι₀ s)
  let ev s := ((D.right (x s)).map _ _).obj (T.π s) ≫
    (e s : D.tensor (y s) (x s) ⟶ D.unit i)
  let c' := T'.toProductCone.lift (Z := D.unit i) coev
  let e' := S'.toCoproductCocone.desc (Z := D.unit i) ev
  let (s : J) : ExactPairing (⟨x s⟩ : HomotopyOneCategory (D.hom i i)) ⟨y s⟩ := P s
  refine ⟨ExactPairing.ofSum (x := fun s => (⟨x s⟩ : HomotopyOneCategory (D.hom i i)))
    (y := fun s => ⟨y s⟩) (fun s => homMk (S.ι₀ s)) (fun s => homMk (T.π s)) ?_ ?_ (homMk c')
    (homMk e') ?_ ?_⟩
  · intro f g hfg
    induction f using Quotient.inductionOn with | _ f
    induction g using Quotient.inductionOn with | _ g
    exact Quotient.sound ⟨S.toCoproductCocone.isoMk fun s => (Quotient.exact (hfg s)).some⟩
  · intro f g hfg
    induction f using Quotient.inductionOn with | _ f
    induction g using Quotient.inductionOn with | _ g
    exact Quotient.sound ⟨T.toProductCone.isoMk fun s => (Quotient.exact (hfg s)).some⟩
  · intro s
    change _ = (P s).coevaluation' ≫ _
    rw [← hc s]
    exact Quotient.sound ⟨T'.toProductCone.liftπ coev s⟩
  · intro s
    change _ = _ ≫ (P s).evaluation'
    rw [← he s]
    exact Quotient.sound ⟨S'.toCoproductCocone.ιDesc ev s⟩

end CatLib.HigherCategory.MultifusionClassification
