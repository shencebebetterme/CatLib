/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:15:33 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.GaugeInvariant
public import CatLib.FusionCategory.FSymbol.NormalForm
public import CatLib.TensorCategory.Recoupling.Pentagon
public import CatLib.FusionCategory.FSymbol.Numbering
public import CatLib.FusionCategory.Matrix.Coherent
public import CatLib.FusionCategory.Grothendieck.MarkingAction

/-! # From a numerical normal form to categorical classification

A gauge normal form on a multiplicity-free rule can be transferred
to arbitrary labelled simple objects. A gauge invariant that recovers
the parameter then classifies marked categories. Forgetting the marking
amounts precisely to allowing a simultaneous relabelling.
-/

@[expose] public section
noncomputable section
/-- On a multiplication table with entries zero or one, preservation of
the trivalent support and preservation of the full rule coincide. -/
theorem CatLib.FusionTable.mem_automorphisms_iff_support
    {n : ℕ} {t : CatLib.FusionTable n} {N : Fin n → Fin n → Fin n → Prop}
    [∀ a b c, Decidable (N a b c)] (table : ∀ a b c, t a b c = if N a b c then 1 else 0)
    (f : Equiv.Perm (Fin n)) :
    f ∈ t.automorphisms ↔ ∀ a b c, N (f a) (f b) (f c) ↔ N a b c := by
  constructor
  · intro p a b c
    have v := p a b c
    rw [table,table] at v
    simpa using (congrArg (fun m : ℕ => m = 1) v).to_iff
  · intro p a b c
    simp only [table,p]

namespace FSymbol
open CategoryTheory MonoidalCategory CatLib TensorCategory
open CatLib.FusionTable (mem_automorphisms_iff_support)
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {k : Type*} [Field k] {n : ℕ} {t : FusionTable n} {e d}

/-- Scalar data for classifying a marked rule. No hypotheses on
categorifications, equivalences or label automorphisms are required. -/
structure MarkedClassification (l : t.Laws e d) (N : Fin n → Fin n → Fin n → Prop)
    [∀ a b c, Decidable (N a b c)]
    (symbol : k → (Recoupling.FSymbol (Fin n) k)) (read : (Recoupling.FSymbol (Fin n) k) → k)
    (valid : k → Prop) : Prop where
  table : ∀ a b c, t a b c = if N a b c then 1 else 0
  left : ∀ a b, N e a b ↔ a = b
  right : ∀ a b, N a e b ↔ a = b
  normalize : ∀ {F G : (Recoupling.FSymbol (Fin n) k)}, FusionMat.Coherent N F G e →
    valid (read F) ∧ ∃ g, UnitalGauge e g ∧ gauge g F = symbol (read F)
  invariant : ∀ F g, read (gauge g F) = read F
  recover : ∀ z, read (symbol z) = z

namespace MarkedClassification

variable {l : t.Laws e d} {N : Fin n → Fin n → Fin n → Prop}
    [∀ a b c, Decidable (N a b c)]
    {symbol : k → (Recoupling.FSymbol (Fin n) k)} {read : (Recoupling.FSymbol (Fin n) k) → k}
    {valid : k → Prop} (h : MarkedClassification l N symbol read valid)
    {C D : Type*} [Category* C] [FusionCategory k C] [Category* D] [FusionCategory k D]

include h in
theorem of_basis (P : Realization k C N) (ε : 𝟙_ C ≅ P.X e)
    (u : P.IsUnital e ε) (p : P.Generates) :
    ∃ R : NormalForm k N e (fun z : Subtype valid => symbol z) C,
      R.basis.X = P.X ∧ (R.parameter : k) = read P.fSymbol := by
  have coh : FusionMat.Coherent N P.fSymbol P.fSymbolInv e :=
    ⟨P.fSymbol_supported, P.fSymbol_pentagon, P.fSymbol_isInverse, P.fSymbol_normalized u,
      h.left,h.right⟩
  obtain ⟨hz,g,hg,v⟩ := h.normalize coh
  exact ⟨NormalForm.ofGauge (family := fun z : Subtype valid => symbol z)
    P u p ⟨_,hz⟩ hg v,rfl,rfl⟩

variable [IsAlgClosed k]

def marking (P : NormalForm k N e (fun z : Subtype valid => symbol z) C) : Categorification l.basedRingData k C :=
  (FusionTable.Realization.ofTable k l C
    (P.basis.classes P.generates) (by
      funext i j a
      rw [categoryTable,P.basis.classes_multiplicity P.generates,h.table])).identification

include h

theorem exists_presentation (Q : Categorification l.basedRingData k C) :
    ∃ P : NormalForm k N e (fun z : Subtype valid => symbol z) C, P.basis.X = fun a => (Q.indices a).rep := by
  have mult (a b c) : fusionMultiplicity k (Q.indices a).rep (Q.indices b).rep (Q.indices c).rep =
      if N a b c then 1 else 0 := by
    change categoryTable k Q.indices a b c = _
    rw [l.marking_table Q,h.table]
  obtain ⟨P,ε,u,p,obj⟩ := Realization.of_numbering (k := k) Q.indices e
    (l.marking_unit Q) h.left h.right mult
  obtain ⟨R,basis,_⟩ := h.of_basis P ε u p
  exact ⟨R,basis.trans obj⟩

def presentation (Q : Categorification l.basedRingData k C) := (h.exists_presentation Q).choose

theorem objects (Q : Categorification l.basedRingData k C) (a : Fin n) :
    (h.presentation Q).basis.X a = (Q.indices a).rep :=
  congrFun (h.exists_presentation Q).choose_spec a

theorem parameter_of_basis (Q : Categorification l.basedRingData k C) (P : Realization k C N)
    (i : ∀ a, Nonempty (P.X a ≅ (Q.indices a).rep)) :
    ((h.presentation Q).parameter : k) = read P.fSymbol := by
  obtain ⟨g,w⟩ := (h.presentation Q).basis.exists_gauge P (𝟭 C)
    (fun a => eqToIso (h.objects Q a) ≪≫ (i a).some.symm)
  rw [(h.presentation Q).assoc] at w
  simpa only [h.recover,h.invariant] using congrArg read w

theorem parameter_marking (P : NormalForm k N e (fun z : Subtype valid => symbol z) C) :
    (h.presentation (h.marking P)).parameter = P.parameter := by
  apply Subtype.ext
  have t := h.parameter_of_basis (h.marking P) P.basis
    (fun a => ⟨(P.basis.repIso P.generates a).symm⟩)
  rw [P.assoc,h.recover] at t
  exact t

theorem based_iff (Q : Categorification l.basedRingData k C) (R : Categorification l.basedRingData k D) :
    Q.BasedEquivalent R ↔ (h.presentation Q).parameter = (h.presentation R).parameter := by
  constructor
  · rintro ⟨E,lin,⟨mon⟩,i⟩
    let := Functor.additive_of_preserves_binary_products E.functor
    obtain ⟨g,w⟩ := (h.presentation Q).basis.exists_gauge (h.presentation R).basis E.functor
      (fun a => E.functor.mapIso (eqToIso (h.objects Q a)) ≪≫
        (i a).some ≪≫ eqToIso (h.objects R a).symm)
    rw [(h.presentation Q).assoc,(h.presentation R).assoc] at w
    apply Subtype.ext
    exact (gauge_iff_of_invariant h.invariant h.recover).mp ⟨g,w.symm⟩ |>.symm
  · intro p
    obtain ⟨E,lin,m,i⟩ := (h.presentation Q).tensor_equivalence (h.presentation R) p
    refine ⟨E,lin,m,?_⟩
    intro a
    rw [← h.objects Q,← h.objects R]
    exact i a

/-- Any section by actual normal forms gives a unique marked representative.
The model categories need not lie in the universe of the category being recognized. -/
theorem existsUnique_based (Q : Categorification l.basedRingData k C)
    {M : Subtype valid → Type*} [∀ z, Category* (M z)] [∀ z, FusionCategory k (M z)]
    (model : ∀ z, NormalForm k N e (fun w : Subtype valid => symbol w) (M z))
    (section_eq : ∀ z, (model z).parameter = z) :
    ∃! z, Q.BasedEquivalent (h.marking (model z)) :=
  FusionTable.Realization.existsUnique_based_of_parameter (h := l) (k := k) ⟨C,Q⟩
    (fun z => ⟨M z,h.marking (model z)⟩)
    (read := fun P => (h.presentation P.identification).parameter)
    (a := (h.presentation Q).parameter)
    (fun z => (h.parameter_marking (model z)).trans (section_eq z))
    (fun P => h.based_iff Q P.identification)

/-- Relabel along any permutation preserving the trivalent support. -/
def reindex (Q : Categorification l.basedRingData k C) (f : Equiv.Perm (Fin n))
    (rel : ∀ a b c, N (f a) (f b) (f c) ↔ N a b c) :
    Categorification l.basedRingData k C :=
  let P : FusionTable.Realization k l := ⟨C,Q⟩
  let g := (mem_automorphisms_iff_support h.table f).mpr rel
  (P.relabelBy l f (fun i j a => (g i j a).symm)).identification

theorem parameter_reindex (Q : Categorification l.basedRingData k C) (f : Equiv.Perm (Fin n))
    (rel : ∀ a b c, N (f a) (f b) (f c) ↔ N a b c) :
    ((h.presentation (h.reindex Q f rel)).parameter : k) =
      read (fun a b c t x y => symbol (h.presentation Q).parameter
        (f a) (f b) (f c) (f t) (f x) (f y)) := by
  let P := (h.presentation Q).basis.reindex f fun a b c => (rel a b c).symm
  rw [h.parameter_of_basis (h.reindex Q f rel) P (fun a => ⟨eqToIso (h.objects Q (f a))⟩)]
  change read (fun a b c t x y => (h.presentation Q).basis.fSymbol
    (f a) (f b) (f c) (f t) (f x) (f y)) = _
  rw [(h.presentation Q).assoc]

theorem tensor_iff_reindex (Q : Categorification l.basedRingData k C)
    (R : Categorification l.basedRingData k D) :
    IsTensorEquivalent k C D ↔
      ∃ (f : Equiv.Perm (Fin n)) (rel : ∀ a b c, N (f a) (f b) (f c) ↔ N a b c),
        Q.BasedEquivalent (h.reindex R f rel) := by
  let P : FusionTable.Realization k l := ⟨C,Q⟩
  let S : FusionTable.Realization k l := ⟨D,R⟩
  refine (P.tensor_iff_exists_carries S).trans ?_
  constructor
  · rintro ⟨σ,a⟩
    exact ⟨σ.val,(mem_automorphisms_iff_support h.table _).mp σ.property,a⟩
  · rintro ⟨f,rel,a⟩
    exact ⟨⟨f,(mem_automorphisms_iff_support h.table f).mpr rel⟩,a⟩

end MarkedClassification
end FSymbol
