/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:49:45 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceCyclic
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Surjectivity of the Eilenberg–Mac Lane trace

Each cyclic summand has an explicit representative. When two summands are
joined, the missing factor is the polarization between them. This factor
is itself the diagonal of a bicharacter, so no divisibility or field
hypothesis on the coefficient group is necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle

variable {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A]

/-- Pull back all three coherence equations along a homomorphism of labels. -/
def pull (f : G →* H) (v : cocycles H A) : cocycles G A :=
  let h : Laws v.val.1 v.val.2 := v.property
  ⟨(fun x y z => v.val.1 (f x) (f y) (f z), fun x y => v.val.2 (f x) (f y)),
    ⟨h.pentagon.comap f, fun x y z => by simpa using h.hexagon_right (f x) (f y) (f z),
      fun x y z => by simpa using h.hexagon_left (f x) (f y) (f z)⟩⟩

/-- Restrict a quadratic form to any group mapping to its source. -/
def pullForm (f : G →* H) (q : quadraticForms H A) : quadraticForms G A :=
  ⟨fun x => q.val (f x), ⟨fun x => by simpa using q.property.1 (f x), fun x y z => by
    simpa only [polar, map_mul] using q.property.2 (f x) (f y) (f z)⟩⟩

/-- Assemble two prescribed representatives, including the cross term of the
quadratic function on their images. Neither summand has to be orthogonal to
the other. -/
def combine (q : quadraticForms H A) (f g : G →* H) (v w : cocycles G A) : cocycles G A :=
  let B : G →* G →* A := MonoidHom.mk' (fun x => (bilinear q (f x)).comp g)
    fun x y => MonoidHom.ext fun z => by simp
  ofBicharacter B * (v*w)

theorem combine_diagonal (q : quadraticForms H A) (f g : G →* H) {v w : cocycles G A}
    (hv : ∀ x, v.val.2 x x = q.val (f x)) (hw : ∀ x, w.val.2 x x = q.val (g x))
    (x : G) : (combine q f g v w).val.2 x x = q.val ((f*g) x) := by
  change bilinear q (f x) (g x) * (v.val.2 x x * w.val.2 x x) = q.val (f x * g x)
  rw [hv, hw, quadratic_mul]

/-- A product of two label maps is realizable whenever their respective
pullbacks of q are realizable. -/
private theorem realize_mul (q : quadraticForms H A) {f g : G →* H}
    (hf : ∃ v : cocycles G A, ∀ x, v.val.2 x x = q.val (f x))
    (hg : ∃ v : cocycles G A, ∀ x, v.val.2 x x = q.val (g x)) :
    ∃ v : cocycles G A, ∀ x, v.val.2 x x = q.val ((f*g) x) := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hg
  exact ⟨combine q f g v w, combine_diagonal q f g hv hw⟩

/-- EGNO 8.4.9, surjectivity. Every quadratic form on a finite abelian
group has an abelian cocycle representative, for arbitrary abelian coefficients. -/
theorem exists_cocycle [Finite G] (q : quadraticForms G A) :
    ∃ v : cocycles G A, ∀ x, v.val.2 x x = q.val x := by
  classical
  obtain ⟨ι, _, n, _, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let V i := Multiplicative (ZMod (n i))
  let inc (i : ι) : V i →* G := e.symm.toMonoidHom.comp (MonoidHom.mulSingle V i)
  let pr (i : ι) : G →* V i := (Pi.evalMonoidHom V i).comp e.toMonoidHom
  let F i := (inc i).comp (pr i)
  have axis (i : ι) : ∃ v : cocycles G A, ∀ x, v.val.2 x x = q.val (F i x) := by
    obtain ⟨v, hv⟩ := exists_cocycle_of_cyclic (pullForm (inc i) q)
    exact ⟨pull (pr i) v, fun x => hv (pr i x)⟩
  have joined (s : Finset ι) : ∃ v : cocycles G A, ∀ x, v.val.2 x x = q.val ((∏ i ∈ s, F i) x) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun x => by simp [quadratic_one]⟩
    | insert i s hi ih => rw [Finset.prod_insert hi]; exact realize_mul q (axis i) ih
  obtain ⟨v,hv⟩ := joined Finset.univ
  refine ⟨v, fun x => (hv x).trans (congrArg q.val ?_)⟩
  apply e.injective
  ext i
  simp [F, inc, pr, MonoidHom.finsetProd_apply, ← map_prod, Finset.prod_apply]

theorem trace_surjective [Finite G] : Function.Surjective (trace G A) := by
  intro q
  obtain ⟨v, hv⟩ := exists_cocycle q
  exact ⟨QuotientGroup.mk v, Subtype.ext (funext hv)⟩

end CatLib.AbelianThreeCocycle
