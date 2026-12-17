/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:54:13 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorSpecialization
public import CatLib.Models.GradedVec.Integral
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.Models.GradedVec.Twist.GradingGroup
public import CatLib.Models.GradedVec.Twist.Gauge
public import CatLib.FusionCategory.Pointed.Classification
public import Mathlib.Algebra.CharP.Reduced

/-! # Integral forms and good reduction of pointed fusion categories

An integral associator `η : G³ → Rˣ` specifies the tensor category of
finite free graded modules over `R`. Specialization is coefficientwise
on this presentation. In every field fiber the simple objects are the
homogeneous lines and the tensor product is multiplication in `G`.

See Etingof and Gelaki, *Reductions of tensor categories modulo primes*,
Example 2.2 and Remark 2.3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
universe u v

/-- A pointed tensor presentation over a ring, with associator `η(a,b,c)`
acting on triples of homogeneous summands. -/
structure PointedForm (R G : Type u) [CommRing R] [Group G] where
  associator : G → G → G → Rˣ
  pentagon : IsAssociatorCocycle associator

namespace PointedForm
variable {R G S L : Type u} [CommRing R] [Group G] [CommRing S] [Field L] (A : PointedForm R G)

/-- Apply `R → S` to the associator. Units remain invertible under reduction. -/
def map (f : R →+* S) : PointedForm S G where
  associator a b c := Units.map f.toMonoidHom (A.associator a b c)
  pentagon := A.pentagon.map _

@[simp] theorem map_id : A.map (RingHom.id R) = A := rfl

/-- Specializing along `R → S → L` agrees with direct specialization. -/
theorem map_comp {T : Type u} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (A.map f).map g = A.map (g.comp f) := rfl

/-- The monoidal structure over `R`, before passage to a field. -/
@[instance_reducible] def monoidal [Finite G] :
    MonoidalCategory (GradedVec.finiteFree R G).FullSubcategory :=
  GradedVec.twistedFiniteFreeMonoidal R G A.associator A.pentagon

/-- The field fiber `Vec_G^(fη)` carries the existing pointed fusion structure. -/
abbrev Fiber (f : R →+* L) := TwistedGradedVec (A.map f).associator (A.map f).pentagon

/-- The line `L_g` in degree `g` is a simple object of the fiber. -/
abbrev line (f : R →+* L) (g : G) : A.Fiber f := GradedVec.line L g

/-- The based multiplication rule `L_g ⊗ L_h ≅ L_(gh)` in any fiber. -/
def lineTensor (f : R →+* L) (g h : G) :
    A.line f g ⊗ A.line f h ≅ A.line f (g*h) :=
  GradedVec.lineTensorIso L g h

/-- The group of simple classes is the same `G` over every field. -/
def gradingGroup (f : R →+* L) : G ≃* (Skeleton (A.Fiber f))ˣ :=
  TwistedGradedVec.gradingGroupEquiv _ _

/-- The simple labels in any two field fibers correspond multiplicatively. -/
def compareFibers {K : Type u} [Field K] (f : R →+* L) (g : R →+* K) :
    (Skeleton (A.Fiber f))ˣ ≃* (Skeleton (A.Fiber g))ˣ :=
  (A.gradingGroup f).symm.trans (A.gradingGroup g)

/-- A `q`-power torsion associator reduces to the trivial associator
in characteristic `q`, even if the original twist was nontrivial. -/
theorem map_eq_trivial_of_prime_power {q : ℕ} (hq : q.Prime) [CharP L q] (f : R →+* L)
    (d : ℕ) (h : ∀ a b c, A.associator a b c ^ (q^d) = 1) :
    (A.map f).associator = fun _ _ _ => 1 := by
  let : Fact q.Prime := ⟨hq⟩
  funext a b c
  apply Units.ext
  apply iterateFrobenius_inj L q d
  have e : (A.map f).associator a b c ^ (q^d) = 1 := by
    change Units.map f.toMonoidHom _ ^ _ = _
    rw [← map_pow, h, map_one]
  rw [Units.val_one, map_one, iterateFrobenius_def, ← Units.val_pow_eq_pow_val, e, Units.val_one]

end PointedForm

variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type v} [Category.{u} C]
  [PointedFusionCategory k C]
local notation "O" => integralClosure ℤ k
local notation "ι" => AlgHom.toRingHom (Subalgebra.val (integralClosure ℤ k))

/-- There is one integral model for all primes. Its generic fiber is
linearly tensor equivalent to `C`, and all associator entries have order
dividing the size of the group of invertible simples. -/
theorem PointedFusionCategory.exists_integral_form :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (A : PointedForm O G)
      (E : A.Fiber ι ≌ C), E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ a b c, A.associator a b c ^ Fintype.card G = 1 := by
  obtain ⟨G,inst,fin,ω,h,E,lin,⟨mon⟩⟩ := exists_twistedGradedEquivalence (C := C) k
  let := Fintype.ofFinite G
  obtain ⟨η,he,hg,ht⟩ := h.integral_representative
  let A : PointedForm O G := ⟨η,he⟩
  obtain ⟨F,⟨m⟩,l⟩ := TwistedGradedVec.equivalent_of_cohomologous h (A.map ι).pentagon hg
  let := F.inverseMonoidal
  exact ⟨G,inst,inferInstance,A,F.symm.trans E,
    inferInstanceAs ((F.inverse ⋙ E.functor).Linear k),⟨inferInstance⟩,ht⟩

/-- Every prime admits a specialization of a pointed fusion category.
The special fiber `A.Fiber f` is a pointed fusion category and the generic
fiber `A.Fiber ι` is tensor equivalent to the given category. -/
theorem PointedFusionCategory.good_reduction [CharZero k] {q : ℕ} (hq : q.Prime) :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (A : PointedForm O G)
      (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (_ : CharP L q)
      (f : O →+* L) (E : A.Fiber ι ≌ C), E.functor.Linear k ∧
        Nonempty E.functor.Monoidal ∧ Nonempty (PointedFusionCategory L (A.Fiber f)) ∧
        Nonempty ((Skeleton C)ˣ ≃* (Skeleton (A.Fiber f))ˣ) := by
  obtain ⟨G,inst,fin,A,E,lin,⟨mon⟩,_⟩ := exists_integral_form (C := C) k
  obtain ⟨L,field,alg,ch,⟨f⟩⟩ := exists_algebraicInteger_reduction k hq
  exact ⟨G,inst,fin,A,L,field,alg,ch,f,E,lin,⟨mon⟩,⟨inferInstance⟩,
    ⟨(Units.mapEquiv (Skeleton.mulEquiv E)).symm.trans (A.compareFibers ι f)⟩⟩

end CatLib
