/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.X6.Cells
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.X6Lift
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.Corner
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Center
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Theorems

/-! # Theorem 1.2 of He, Liu and Palcoux

The source is specified by the principal graph, the elementary
four-graph connection and positivity. The target is any positive
realization of the Fibonacci Hecke generator rules of type A₃.
Only the path to vertex 1 is used in the comparison.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory
open scoped Classical goldenRatio
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

variable {A : FusionModel.{0,0,0} ℂ} (P : Principal A)
    {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [IsIdempotentComplete B]
    {V : Horizontal.Vertex → B} {G : B ⥤ B} [G.Additive] [G.Linear ℂ]
    {g : Connection.Vertical V G Horizontal.edge}
    {L : A.carrier ⥤ B ⥤ B} [L.LaxMonoidal]
    (J : Horizontal.Corner g (fun i => (P.e i).rep) L)
    (positive : IsPseudoUnitary A.carrier)
    {C : Type} [Category.{0} C] [FusionCategory ℂ C]
    (H : HeckeRules C) (pu : IsPseudoUnitary C)

include J in
theorem Principal.cells6 (i : SimpleClass A.carrier)
    (d : fusionFPDim ℂ i.rep = 8 + 12*φ) : Nonempty (AlgebraX6.Cells i.rep) := by
  rw [P.largest i d]
  let := J.system.add 1
  let := J.system.lin 1
  obtain ⟨h,c,disp⟩ := J.system.x6
  exact Flat.X6.cells (c := c) disp J.basis J.regular6

include J positive in
/-- The connection supplies a positive Hecke realization as the dual
of a two-simple module. Its construction needs no chosen Hecke category. -/
theorem Principal.hecke_dual :
    ∃ M : SemisimpleModuleModel.{0} ℂ A.carrier, Nat.card (SimpleClass M.carrier) = 2 ∧
      Nonempty (HeckeRules M.partner.carrier) ∧ IsPseudoUnitary M.partner.carrier := by
  obtain ⟨a⟩ := P.exceptional_center positive
  exact a.hecke_partner P.seven (a.exceptional_two (a.exceptional_iff.mp P.seven) (P.cells6 J))

include J positive in
theorem Principal.unique_hecke :
    ∃! x : TensorClass.{0} ℂ, ∃ D : FusionModel.{0,0,0} ℂ,
      D.tensorClass = x ∧ Nonempty (HeckeRules D.carrier) ∧ IsPseudoUnitary D.carrier := by
  obtain ⟨M,_,⟨K⟩,pv⟩ := P.hecke_dual J positive
  refine ⟨M.partner.tensorClass,⟨M.partner,rfl,⟨K⟩,pv⟩,?_⟩
  rintro x ⟨D,rfl,⟨H⟩,pu⟩
  obtain ⟨E,mon,_,lin,_⟩ := H.equivalence_of_positive K pu pv
  exact FusionModel.tensorClass_eq.mpr ⟨E,lin,mon⟩

include J positive H pu in
/-- The principal even category is Morita equivalent to the positive
Hecke category. Their centers are braided equivalent, and the even
parts are linearly monoidally equivalent. -/
theorem theorem1_2 :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ A.carrier C ∧
    HaveEquivalentCenters ℂ A.carrier C ∧
    ∃ e : A.carrier ≌ P.odd.partner.carrier,
      e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨a⟩ := P.exceptional_center positive
  exact HeckeCenter.theorem1_2_of_cells H pu A P.odd.partner a P.seven
    (P.cells6 J) P.odd.partner_morita (P.dual_seven a P.seven)

include J positive H pu in
/-- Among the noncommutative rank-seven categories, membership in
the Hecke Morita class characterizes the principal tensor class.
In particular, two positive realizations of the principal presentation
give linearly tensor equivalent categories. -/
theorem Principal.recognize_even (D : FusionModel.{0,0,0} ℂ)
    (d : NoncommutativeSeven D.carrier) :
    AreCategoricallyMoritaEquivalent.{0,0} ℂ C D.carrier ↔
      ∃ e : A.carrier ≌ D.carrier, e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal := by
  have b := (theorem1_2 P J positive H pu).1
  constructor
  · intro q
    obtain ⟨a⟩ := P.exceptional_center positive
    obtain ⟨h,M,_,hm,⟨t⟩⟩ := a.comparison_at_two H b P.seven
    obtain ⟨F,⟨mon⟩,add,lin,eq,swap⟩ := H.reversing_of_positive pu
    exact h.even_parts H swap hm A D t (b.trans q) d.1 d.2
  · rintro ⟨e,lin,⟨mon⟩⟩
    exact b.symm.trans (areCategoricallyMoritaEquivalent_of_tensorEquivalence e)

include J positive in
/-- Independence of the choice of either realization and of the
ambient categories in which the two connections are given. -/
theorem Principal.equivalent {D : FusionModel.{0,0,0} ℂ} (Q : Principal D)
    {E : Type*} [Category* E] [Preadditive E] [Linear ℂ E] [IsIdempotentComplete E]
    {W : Horizontal.Vertex → E} {F : E ⥤ E} [F.Additive] [F.Linear ℂ]
    {f : Connection.Vertical W F Horizontal.edge}
    {R : D.carrier ⥤ E ⥤ E} [R.LaxMonoidal]
    (K : Horizontal.Corner f (fun i => (Q.e i).rep) R) (p : IsPseudoUnitary D.carrier) :
    ∃ e : A.carrier ≌ D.carrier, e.functor.Linear ℂ ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨M,_,⟨H⟩,pu⟩ := P.hecke_dual J positive
  exact (P.recognize_even J positive H pu D Q.seven).mp (theorem1_2 Q K p H pu).1.symm

end CatLib.MoritaClassification
