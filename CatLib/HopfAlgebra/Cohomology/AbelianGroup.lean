/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:15:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Cohomology.QuotientBasis
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Finite generation for finite abelian groups in any characteristic

Choose cyclic coordinates of the group. On each step of the resolution
the two middle terms acquire a translation basis indexed by one further
cyclic factor. After all factors are used the indexing set is the group
itself, so the resulting representation is free. More generally one can
start with an abelian quotient whose kernel has order invertible in the
field, in which case this last representation is still projective. This argument includes
modular characteristic and works for arbitrary coefficient representations
of finite dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfCohomology
open CategoryTheory MonoidalCategory ModuleRep YonedaAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

universe u v

variable {k : Type u} [Field k] {G : Type u} [Group G]

namespace TranslationBasis

private theorem shift {n : ℕ} {A : Fin (n+1) → Type} [∀ i, Group (A i)] {B : Type} [Group B]
    (f : ∀ i, G →* A i) (g : G →* B)
    (h : Function.Bijective (fun x : G => (g x, fun i => f i x))) :
    Function.Bijective (fun x : G => (((f 0).prod g) x, fun i : Fin n => f i.succ x)) := by
  constructor
  · intro x y e
    have a := congrArg Prod.fst e
    have b := congrArg Prod.snd e
    apply h.1
    refine Prod.ext (congrArg Prod.snd a) (funext fun i => ?_)
    cases i using Fin.cases with
    | zero => exact congrArg Prod.fst a
    | succ i => exact congrFun b i
  · rintro ⟨⟨a,b⟩,u⟩
    obtain ⟨x,hx⟩ := h.2 (b,Fin.cons a u)
    have hx' : ∀ i, f i x = Fin.cons a u i := congrFun (congrArg Prod.snd hx)
    exact ⟨x,Prod.ext (Prod.ext (by simpa using hx' 0) (congrArg Prod.fst hx))
      (funext fun i => by simpa using hx' i.succ)⟩

/-- The action on the given basis and the unused cyclic coordinates
together identify the group. Incorporate one coordinate at a time. -/
theorem resolves [Finite G] {L : Type u} [Group L] (π : G →* L)
    (sur : Function.Surjective π) (nz : (Nat.card π.ker : k) ≠ 0)
    {n : ℕ} {A : Fin n → Type} [∀ i, Group (A i)] [∀ i, Finite (A i)]
    (f : ∀ i, L →* A i) (s : Fin n → TwoStep (𝟙_ (Diagonal k (MonoidAlgebra k G))))
    (hp : ∀ i, TranslationBasis k ((f i).comp π) (s i).P)
    (hq : ∀ i, TranslationBasis k ((f i).comp π) (s i).Q)
    {B : Type} [Group B] [Finite B] {g : L →* B}
    {X : Diagonal k (MonoidAlgebra k G)} (b : TranslationBasis k (g.comp π) X)
    (h : Function.Bijective (fun x : L => (g x, fun i => f i x))) : Resolves s X := by
  induction n generalizing B X with
  | zero =>
    have bij : Function.Bijective g := by
      constructor
      · exact fun x y e => h.1 (Prod.ext e (Subsingleton.elim _ _))
      · intro y
        obtain ⟨x,hx⟩ := h.2 (y,fun i => Fin.elim0 i)
        exact ⟨x,congrArg Prod.fst hx⟩
    have eq : (g.comp π).ker = π.ker := by
      ext x
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, ← map_one g, bij.1.eq_iff]
    let := b.projective (bij.2.comp sur) (by rw [eq]; exact nz)
    let := b.finite
    exact .projective _
  | succ n ih =>
    have t := shift f g h
    refine .step 0 _ (.reindex Fin.succ ?_) (.reindex Fin.succ ?_)
    · exact ih (g := (f 0).prod g) (fun i => f i.succ) (s ∘ Fin.succ) (fun i => hp i.succ)
        (fun i => hq i.succ) ((hp 0).tensor b) t
    · exact ih (g := (f 0).prod g) (fun i => f i.succ) (s ∘ Fin.succ) (fun i => hp i.succ)
        (fun i => hq i.succ) ((hq 0).tensor b) t

end TranslationBasis

/-- For a finite group with an abelian quotient of invertible kernel order,
the graded cohomology algebra is of finite type and every finite-dimensional module's self-extensions have
finitely many generators under the cohomology action. -/
theorem HasTensorPeriods.of_abelian_quotient [Finite G] {L : Type u} [CommGroup L] (π : G →* L)
    (sur : Function.Surjective π) (nz : (Nat.card π.ker : k) ≠ 0) :
    HasTensorPeriods k (MonoidAlgebra k G) := by
  let : Finite L := Finite.of_surjective π sur
  obtain ⟨ι,t,n,hn,⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite L
  let a := (Fintype.equivFin ι).symm
  let A i := Multiplicative (ZMod (n (a i)))
  let (i : ι) : NeZero (n i) := ⟨(Nat.lt_trans Nat.zero_lt_one (hn i)).ne'⟩
  let f (i : Fin (Fintype.card ι)) : L →* A i := (Pi.evalMonoidHom _ (a i)).comp e.toMonoidHom
  choose s hp hq using fun i => cyclic_period k ((f i).comp π)
  refine ⟨_, inferInstance, s, ?_⟩
  refine TranslationBasis.resolves (g := 1) π sur nz f s hp hq (TranslationBasis.unit k G) ?_
  constructor
  · intro x y h
    apply e.injective
    funext i
    obtain ⟨j,rfl⟩ := a.surjective i
    exact congrFun (congrArg Prod.snd h) j
  · rintro ⟨_,y⟩
    let r := Equiv.piCongrLeft (fun i => Multiplicative (ZMod (n i))) a
    obtain ⟨x,hx⟩ := e.surjective (r y)
    refine ⟨x,Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_)⟩
    change e x (a i) = y i
    rw [hx]
    exact congrFun (r.symm_apply_apply y) i

theorem of_abelian_quotient [Finite G] {L : Type u} [CommGroup L] (π : G →* L)
    (sur : Function.Surjective π) (nz : (Nat.card π.ker : k) ≠ 0) :
    FiniteGeneration k (MonoidAlgebra k G) :=
  (HasTensorPeriods.of_abelian_quotient π sur nz).finiteGeneration

/-- In particular any finite abelian group is allowed, including in modular
characteristic, with no bound on the number of cyclic factors. -/
theorem of_commGroup (k : Type u) [Field k] (G : Type u) [CommGroup G] [Finite G] :
    FiniteGeneration k (MonoidAlgebra k G) :=
  of_abelian_quotient (MonoidHom.id G) Function.surjective_id (by simp)

/-- Only the order of the commutator subgroup needs to be invertible. -/
theorem of_commutator [Finite G] (nz : (Nat.card (commutator G) : k) ≠ 0) :
    FiniteGeneration k (MonoidAlgebra k G) := by
  apply of_abelian_quotient (Abelianization.of (G := G))
  · exact QuotientGroup.mk_surjective
  · rwa [Abelianization.ker_of]

end CatLib.HopfCohomology
