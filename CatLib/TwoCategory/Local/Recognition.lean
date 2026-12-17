/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:27:06 +08:00
-/
module

public import CatLib.TwoCategory.Local.Resize
public import CatLib.TwoCategory.Local.TrivialComponent
public import CatLib.TwoCategory.Local.Forget
public import CatLib.TwoCategory.Local.RankComparison
public import CatLib.TwoCategory.LocalEquivalence

/-! # Recognizing 2Vect from a generator with trivial loops

Postcomposition sends an object to the 2-vector space of arrows
into it from the generator. The comparison is locally an equivalence
by reconstruction and the automatic module structure over a category
generated additively by its tensor unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Comparison
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u v

variable {B : Type v} [Bicategory.{u+1,u+1} B]
  (k : Type u) [Field k] [IsAlgClosed k]
  [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
  [LocallyFiniteSemisimple k B] [HasAdjoints B] (G : B)

/-- The linear representable with values in the standard universe of 2Vect. -/
def toTwoVect : Pseudofunctor B (TwoVect.{u,u+1} k) :=
  ((pseudofunctor G k).comp (ModCat.forgetAction k (EndMonoidal G)).toPseudofunctor).comp
    (TwoVect.Resize.pseudofunctor k)

omit [HasAdjoints B] [IsAlgClosed k] in
theorem rank_toTwoVect (X : B) :
    TwoVect.rank ((toTwoVect k G).obj X) = Nat.card (SimpleClass (G ⟶ X)) :=
  TwoVect.Resize.rank_obj (obj G k X).toTwoVect

variable [SimpleObject G]

/-- All linear functors between the representables have a module
structure when the loops are finite sums of identity 1-cells. -/
theorem local_toTwoVect (g : Generates G)
    (units : ∀ F : EndMonoidal G, IsSumOfTensorUnits F) (X Y : B) :
    ((toTwoVect k G).mapFunctor X Y).IsEquivalence := by
  let := endMultifusion k G
  let := locallyEquivalent k g X Y
  let := ModCat.forget_isEquivalence units (obj G k X) (obj G k Y)
  exact inferInstanceAs ((((pseudofunctor G k).mapFunctor X Y) ⋙
    ModCat.forget (obj G k X) (obj G k Y)) ⋙
    TwoVect.Resize.onHom (obj G k X).toTwoVect (obj G k Y).toTwoVect).IsEquivalence

local instance piZeros {D : Type*} [Category* D] [Limits.HasZeroMorphisms D] (n : ℕ) :
    Limits.HasZeroMorphisms (Fin n → D) where
  zero _ _ := ⟨fun _ => 0⟩
  comp_zero f Z := funext fun i => Limits.HasZeroMorphisms.comp_zero (f i) (Z i)
  zero_comp X {_ _} f := funext fun i => Limits.HasZeroMorphisms.zero_comp (X i) (f i)

omit [IsAlgClosed k] [HasAdjoints B] [SimpleObject G] in
/-- A sum of copies of the generator yields the corresponding product
of its loop category when evaluated by the representable. -/
theorem rank_sum {n : ℕ} {P : B} (q : DirectSum (fun _ : Fin n => G) P) :
    TwoVect.rank ((toTwoVect k G).obj P) =
      Nat.card (SimpleClass (Fin n → EndMonoidal G)) := by
  rw [rank_toTwoVect]
  let := q.universal G
  exact Nat.card_congr (SimpleClass.equivOfEquivalence (project q.π G).asEquivalence)

include k in
omit [IsAlgClosed k] [HasAdjoints B] in
/-- Every simple loop is isomorphic to the identity, so each loop
is a finite biproduct of identities. -/
theorem loop_sums (h : Subsingleton (SimpleClass (G ⟶ G))) (F : EndMonoidal G) :
    IsSumOfTensorUnits F := by
  obtain ⟨n, V, hs, ⟨e⟩⟩ := LocallyFiniteSemisimple.semisimple (k := k) F
  let (i : Fin n) : Simple (V i) := hs i
  have iso (i : Fin n) : Nonempty (V i ≅ 𝟙 G) :=
    SimpleClass.of_eq_iff.mp (h.elim (SimpleClass.of (V i)) (SimpleClass.of (𝟙 G)))
  exact ⟨n, ⟨e ≪≫ Limits.biproduct.mapIso (fun i => (iso i).some)⟩⟩

include k in
omit [IsAlgClosed k] in
/-- Connectedness yields a generator using only sums and decomposition
of the objects into simples. -/
theorem generates_simple (sums : HasFiniteSums B) (decomp : HasSimpleDecompositions B)
    (conn : Connected B) : Generates G := by
  apply generates_of_simples sums decomp
  intro Y hy
  obtain ⟨F, hF⟩ := conn G Y inferInstance hy
  let := HasAdjoints.isLeftAdjoint F
  let d := Bicategory.Adjunction.ofIsLeftAdjoint F
  let := counit_isSplitEpi k d hF
  exact ⟨⟨F, _, ⟨section_ d.counit, d.counit, IsSplitEpi.id _⟩⟩⟩

/-- A generator with a single simple loop represents all of 2Vect.
A target of rank `n` comes from a sum of `n` copies of the generator. -/
def twoVectOfGenerator (sums : HasFiniteSums B) (g : Generates G)
    (r : Subsingleton (SimpleClass (G ⟶ G))) : Biequivalence B (TwoVect.{u,u+1} k) where
  functor := toTwoVect k G
  isBiequivalence := {
    onHom := local_toTwoVect k G g (loop_sums k G r)
    onObjects := by
      intro X
      obtain ⟨P,⟨q⟩⟩ := sums (TwoVect.rank X) (fun _ => G)
      refine ⟨P, TwoVect.equivalent_iff_rank_eq.mpr ?_⟩
      rw [rank_sum k G q]
      let := endFusion k G
      exact TwoVect.card_simpleClass_fin k (EndMonoidal G) (TwoVect.rank X) }

/-- This recognition principle does not assume a finite set of simple
objects or the existence of every condensation splitting. -/
def twoVectOfConnected (sums : HasFiniteSums B) (decomp : HasSimpleDecompositions B)
    (conn : Connected B) (r : Subsingleton (SimpleClass (G ⟶ G))) :
    Biequivalence B (TwoVect.{u,u+1} k) :=
  twoVectOfGenerator k G sums (generates_simple k G sums decomp conn) r

end CatLib.TwoCategory.Comparison
