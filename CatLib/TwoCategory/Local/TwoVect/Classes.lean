/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:01:05 +08:00
-/
module

public import CatLib.TwoCategory.Local.Simple
public import CatLib.TwoCategory.Local.TwoVect.Comparison
public import CatLib.TwoCategory.Generator
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma

/-! # Equivalence classes of simple braided module categories

A module equivalence induces a bijection on possible braidings. The fibre
of the forgetful map on equivalence classes is therefore the quotient of
the braidings by module autoequivalences. If the underlying simple module
categories have a finite list of representatives, finiteness for the
braided ones is equivalent to finiteness of those orbit sets.

The transport uses the lineator equation of Davydov–Nikshych, Definition
4.2. Only the final step, which detects simplicity after forgetting the
braiding, needs the multifusion hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t

section Transport

variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {M N P : ModCat.{v,u} k C}

/-- Equip a fixed underlying module category with a chosen module braiding. -/
def withBraiding (M : ModCat.{v,u} k C) (s : ModuleBraiding C M.carrier) :
    BraidedModCat.{v,u} k C := ⟨M, s⟩

/-- Reindex a braiding along a module equivalence by conjugating with
the lineator, then taking preimages under the fully faithful functor. -/
def reindex (e : Bicategory.Equivalence M N) (t : ModuleBraiding C N.carrier) :
    ModuleBraiding C M.carrier :=
  let E := ModCat.toModuleEquivalence e
  let ff := Functor.FullyFaithful.ofFullyFaithful E.toFunctor
  ⟨ActionIso.pullback ff t.val, ActionIso.pullback_laws ff t.val t.property⟩

/-- The lineator of the equivalence intertwines the reindexed braiding
with the original braiding. -/
theorem reindex_preserves (e : Bicategory.Equivalence M N) (t : ModuleBraiding C N.carrier) :
    preserves (withBraiding M (reindex e t)) (withBraiding N t) e.hom := by
  intro X m
  let E := ModCat.toModuleEquivalence e
  let ff := Functor.FullyFaithful.ofFullyFaithful E.toFunctor
  exact (ActionIso.pullback_app ff t.val X m).symm

/-- A change of representative of an underlying module category lifts to
an equivalence of braided modules. -/
def reindexEquivalence (e : Bicategory.Equivalence M N) (t : ModuleBraiding C N.carrier) :
    Bicategory.Equivalence (withBraiding M (reindex e t)) (withBraiding N t) :=
  liftEquivalence e (reindex_preserves e t)

/-- The intertwining equation determines the braiding on the source. -/
theorem reindex_eq_iff (e : Bicategory.Equivalence M N) (t : ModuleBraiding C N.carrier)
    (s : ModuleBraiding C M.carrier) :
    reindex e t = s ↔ preserves (withBraiding M s) (withBraiding N t) e.hom := by
  constructor
  · rintro rfl
    exact reindex_preserves e t
  intro h
  let : e.hom.obj.toFunctor.Faithful :=
    inferInstanceAs (ModCat.toModuleEquivalence e).toFunctor.Faithful
  apply Subtype.ext
  apply Iso.ext
  apply NatTrans.ext
  funext x
  rcases x with ⟨X, m⟩
  apply e.hom.obj.toFunctor.map_injective
  apply (cancel_epi (μₗ e.hom.obj.toFunctor X m)).mp
  exact (reindex_preserves e t X m).symm.trans (h X m)

@[simp] theorem reindex_id (s : ModuleBraiding C M.carrier) :
    reindex (Bicategory.Equivalence.id M) s = s :=
  (reindex_eq_iff _ _ _).mpr (preserves_id _)

/-- Reindexing is insensitive to the choice of a naturally isomorphic
module equivalence. -/
theorem reindex_of_iso {e d : Bicategory.Equivalence M N} (i : e.hom ≅ d.hom)
    (t : ModuleBraiding C N.carrier) : reindex e t = reindex d t :=
  (reindex_eq_iff _ _ _).mpr (preserves_of_iso i (reindex_preserves d t))

theorem reindex_chain (e : Bicategory.Equivalence M N) (d : Bicategory.Equivalence N P)
    (t : ModuleBraiding C P.carrier) : reindex (chain e d) t = reindex e (reindex d t) :=
  (reindex_eq_iff _ _ _).mpr
    (preserves_comp (reindex_preserves e _) (reindex_preserves d t))

/-- Reindexing is a bijection, inverted by reindexing along the inverse
module equivalence. -/
def reindexEquiv (e : Bicategory.Equivalence M N) :
    ModuleBraiding C N.carrier ≃ ModuleBraiding C M.carrier where
  toFun := reindex e
  invFun := reindex (reverse e)
  left_inv t := (reindex_eq_iff _ _ _).mpr (reindexEquivalence e t).inv.property
  right_inv s := (reindex_eq_iff _ _ _).mpr (reindexEquivalence (reverse e) s).inv.property

/-- Two braidings belong to the same orbit when a module autoequivalence
reindexes the second to the first. -/
def braidingSetoid (M : ModCat.{v,u} k C) : Setoid (ModuleBraiding C M.carrier) where
  r s t := ∃ e : Bicategory.Equivalence M M, reindex e t = s
  iseqv := {
    refl s := ⟨Bicategory.Equivalence.id M, reindex_id s⟩
    symm := by
      rintro s t ⟨e, rfl⟩
      exact ⟨reverse e, (reindexEquiv e).left_inv t⟩
    trans := by
      rintro s t r ⟨e, rfl⟩ ⟨d, rfl⟩
      exact ⟨chain e d, reindex_chain e d r⟩ }

/-- Braidings on a fixed module category modulo module autoequivalences. -/
abbrev BraidingOrbits (M : ModCat.{v,u} k C) := Quotient (braidingSetoid M)

/-- An orbit is exactly a braided equivalence class over a fixed base. -/
theorem orbit_eq_iff (M : ModCat.{v,u} k C) (s t : ModuleBraiding C M.carrier) :
    Quotient.mk (braidingSetoid M) s = Quotient.mk (braidingSetoid M) t ↔
      Nonempty (Bicategory.Equivalence (withBraiding M s) (withBraiding M t)) := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := Quotient.exact h
    exact ⟨liftEquivalence e ((reindex_eq_iff e t s).mp he)⟩
  · rintro ⟨d⟩
    let e := mapEquivalence (forget k C).toPseudofunctor d
    exact Quotient.sound ⟨e, (reindex_eq_iff e t s).mpr d.hom.property⟩

/-- Reindexing identifies the orbit sets for equivalent underlying module
categories. The lifted equivalences conjugate the braided functors. -/
def orbitEquiv (e : Bicategory.Equivalence M N) : BraidingOrbits N ≃ BraidingOrbits M := by
  refine Quotient.congr (reindexEquiv e) fun s t => ?_
  have lift (U : ModCat.{v,u} k C) (p q : ModuleBraiding C U.carrier) :
      (braidingSetoid U).r p q ↔
        Nonempty (Bicategory.Equivalence (withBraiding U p) (withBraiding U q)) :=
    Iff.trans ⟨Quotient.sound, Quotient.exact⟩ (orbit_eq_iff U p q)
  rw [lift, lift]
  constructor
  · rintro ⟨d⟩
    exact ⟨chain (chain (reindexEquivalence e s) d) (reverse (reindexEquivalence e t))⟩
  · rintro ⟨d⟩
    exact ⟨chain (chain (reverse (reindexEquivalence e s)) d) (reindexEquivalence e t)⟩

@[simp] theorem orbitEquiv_mk (e : Bicategory.Equivalence M N)
    (t : ModuleBraiding C N.carrier) :
    orbitEquiv e (Quotient.mk (braidingSetoid N) t) =
      Quotient.mk (braidingSetoid M) (reindex e t) := rfl

/-- Two different choices of underlying equivalence always induce the
same map on orbits, even if they differ on individual braidings. -/
theorem orbitEquiv_eq (e d : Bicategory.Equivalence M N) : orbitEquiv e = orbitEquiv d := by
  apply Equiv.ext
  intro q
  refine Quotient.inductionOn q fun t => ?_
  exact (orbit_eq_iff M (reindex e t) (reindex d t)).mpr
    ⟨chain (reindexEquivalence e t) (reverse (reindexEquivalence d t))⟩

/-- Finitely many orbits are enough even when the family of individual
braidings is infinite. -/
def FiniteBraidingOrbits (M : ModCat.{v,u} k C) : Prop := Finite (BraidingOrbits M)

theorem finiteBraidingOrbits_of_finite (M : ModCat.{v,u} k C)
    (h : Finite (ModuleBraiding C M.carrier)) : FiniteBraidingOrbits M := by
  unfold FiniteBraidingOrbits
  infer_instance

theorem finiteBraidingOrbits_iff (e : Bicategory.Equivalence M N) :
    FiniteBraidingOrbits M ↔ FiniteBraidingOrbits N := by
  unfold FiniteBraidingOrbits
  exact ⟨fun _ => Finite.of_equiv _ (orbitEquiv e).symm,
    fun _ => Finite.of_equiv _ (orbitEquiv e)⟩

end Transport

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type t} [Category.{v} C]
  [MultifusionCategory k C] [BraidedCategory C]

/-- Choose one braided module from each orbit over each underlying simple
representative. The family only needs to cover those simple modules that
admit some braiding. Entries with no braidings contribute no indices. -/
theorem finiteSimpleObjects_of_representatives {n : ℕ} (D : Fin n → ModCat.{v,u} k C)
    (hD : ∀ i, SimpleObject (D i))
    (cover : ∀ M : ModCat.{v,u} k C, SimpleObject M → Nonempty (ModuleBraiding C M.carrier) →
      ∃ i, Nonempty (Bicategory.Equivalence (D i) M))
    (fib : ∀ i, FiniteBraidingOrbits (D i)) :
    FiniteSimpleObjects (BraidedModCat.{v,u} k C) := by
  classical
  let I := Σ i : Fin n, BraidingOrbits (D i)
  let : ∀ i : Fin n, Finite (BraidingOrbits (D i)) := fib
  let : Fintype I := Fintype.ofFinite I
  let r (j : I) := withBraiding (D j.1) j.2.out
  let a := Fintype.equivFin I
  refine ⟨Fintype.card I, fun i => r (a.symm i), fun i =>
    (simpleObject_iff _).mpr (hD (a.symm i).1), ?_⟩
  intro Y hY
  obtain ⟨i, ⟨e⟩⟩ := cover Y.base ((simpleObject_iff _).mp hY) ⟨Y.braiding⟩
  let s := reindex e Y.braiding
  let q : BraidingOrbits (D i) := Quotient.mk _ s
  obtain ⟨g⟩ := (orbit_eq_iff (D i) q.out s).mp (Quotient.out_eq q)
  let j : I := ⟨i, q⟩
  refine ⟨a j, ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]
  exact ⟨chain g (reindexEquivalence e Y.braiding)⟩

/-- Transfer finiteness to the braided modules by checking orbit sets on
simple underlying modules. -/
theorem finiteSimpleObjects_of_orbits (h : FiniteSimpleObjects (ModCat.{v,u} k C))
    (fib : ∀ M : ModCat.{v,u} k C, SimpleObject M → FiniteBraidingOrbits M) :
    FiniteSimpleObjects (BraidedModCat.{v,u} k C) := by
  obtain ⟨_, D, hD, cover⟩ := h
  exact finiteSimpleObjects_of_representatives D hD (fun M hM _ => cover M hM)
    (fun i => fib _ (hD i))

/-- Finiteness of all possible braidings on each simple module category
suffices for finiteness of simple braided module categories. -/
theorem finiteSimpleObjects (h : FiniteSimpleObjects (ModCat.{v,u} k C))
    (fib : ∀ M : ModCat.{v,u} k C, SimpleObject M → Finite (ModuleBraiding C M.carrier)) :
    FiniteSimpleObjects (BraidedModCat.{v,u} k C) :=
  finiteSimpleObjects_of_orbits h fun M hM => finiteBraidingOrbits_of_finite M (fib M hM)

/-- Conversely, every orbit over a simple module category must occur in
any complete list of simple braided representatives. -/
theorem finiteBraidingOrbits_of_finiteSimpleObjects
    (h : FiniteSimpleObjects (BraidedModCat.{v,u} k C)) (M : ModCat.{v,u} k C)
    (hM : SimpleObject M) : FiniteBraidingOrbits M := by
  classical
  obtain ⟨n, D, _, cover⟩ := h
  have rep (q : BraidingOrbits M) :
      ∃ i, Nonempty (Bicategory.Equivalence (D i) (withBraiding M q.out)) :=
    cover _ ((simpleObject_iff _).mpr hM)
  choose f hf using rep
  apply Finite.of_injective f
  intro q p hqp
  obtain ⟨e⟩ := hf q
  obtain ⟨d⟩ := hf p
  rw [hqp] at e
  exact (Quotient.out_eq q).symm.trans (((orbit_eq_iff M q.out p.out).mpr
    ⟨chain (reverse e) d⟩).trans (Quotient.out_eq p))

/-- An unconditional criterion. The underlying support must be finite up
to equivalence, with finitely many orbits on the chosen representatives. -/
theorem finiteSimpleObjects_iff_representatives :
    FiniteSimpleObjects (BraidedModCat.{v,u} k C) ↔
      ∃ (n : ℕ) (D : Fin n → ModCat.{v,u} k C), (∀ i, SimpleObject (D i)) ∧
        (∀ M : ModCat.{v,u} k C, SimpleObject M → Nonempty (ModuleBraiding C M.carrier) →
          ∃ i, Nonempty (Bicategory.Equivalence (D i) M)) ∧
        ∀ i, FiniteBraidingOrbits (D i) := by
  constructor
  · intro h
    have fib := finiteBraidingOrbits_of_finiteSimpleObjects h
    obtain ⟨n, Y, hY, cover⟩ := h
    have hD (i : Fin n) := (simpleObject_iff _).mp (hY i)
    refine ⟨n, fun i => (Y i).base, hD, ?_, fun i => fib _ (hD i)⟩
    rintro M hM ⟨s⟩
    obtain ⟨i, ⟨e⟩⟩ := cover (withBraiding M s) ((simpleObject_iff _).mpr hM)
    exact ⟨i, ⟨mapEquivalence (forget k C).toPseudofunctor e⟩⟩
  · rintro ⟨_, D, hD, cover, fib⟩
    exact finiteSimpleObjects_of_representatives D hD cover fib

/-- The exact additional finiteness requirement over a finite family of
simple module categories is finiteness of the orbit sets. -/
theorem finiteSimpleObjects_iff (h : FiniteSimpleObjects (ModCat.{v,u} k C)) :
    FiniteSimpleObjects (BraidedModCat.{v,u} k C) ↔
      ∀ M : ModCat.{v,u} k C, SimpleObject M → FiniteBraidingOrbits M :=
  ⟨finiteBraidingOrbits_of_finiteSimpleObjects, finiteSimpleObjects_of_orbits h⟩

end CatLib.TwoCategory.TwoVect.BraidedModCat
