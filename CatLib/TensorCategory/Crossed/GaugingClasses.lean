/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:21:43 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.GaugingEquivalence
public import CatLib.TensorCategory.Equivariantization.Fusion

/-! # Equivalence classes for gauging (EGNO 8.24.3)

The group is fixed, so equivalences on the braided side preserve the
specified functor from Rep(G) up to monoidal natural isomorphism.
Crossed categories allow an independent universe for the group. For
equivariantization, its universe agrees with that of the coefficient field.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging

open CategoryTheory MonoidalCategory CrossedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

-- The carrier needs the separate hom universe v and the arbitrary object universe w.
set_option linter.checkUnivs false
universe v w u
section
variable (k : Type u) (G : Type*) [Field k] [IsAlgClosed k] [Group G]

/-- A braided G-crossed fusion category with its chosen grading. -/
structure Crossed where
  carrier : Type (max u v w)
  [category : Category.{v} carrier]
  [fusion : FusionCategory k carrier]
  [simples : Fintype (SimpleClass carrier)]
  [action : CategoricalGroupAction G carrier]
  [tensorAction : TensorGroupAction k G carrier]
  grading : FusionGrading k carrier G
  crossing : CrossedBraiding grading

attribute [instance] Crossed.category Crossed.fusion Crossed.simples Crossed.action Crossed.tensorAction

variable {k G}

/-- Identify representatives related by an actual crossed braided equivalence. -/
def Crossed.Equivalent (X Y : Crossed.{v,w} k G) : Prop :=
  Nonempty (CrossedEquivalence X.crossing Y.crossing)

end

variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G]

/-- A braided fusion category with a fully faithful braided linear
tensor functor from Rep(G). -/
structure Marked where
  carrier : Type (max u v w)
  [category : Category.{v} carrier]
  [fusion : FusionCategory k carrier]
  [braiding : BraidedCategory carrier]
  inclusion : FDRep k G ⥤ carrier
  [braided : inclusion.Braided]
  [additive : inclusion.Additive]
  [linear : inclusion.Linear k]
  [full : inclusion.Full]
  [faithful : inclusion.Faithful]

attribute [instance] Marked.category Marked.fusion Marked.braiding Marked.braided
  Marked.additive Marked.linear Marked.full Marked.faithful

variable {k G}

/-- Identify representatives related by a braided equivalence over Rep(G). -/
def Marked.Equivalent (X Y : Marked.{v,w} k G) : Prop :=
  ∃ F : X.carrier ⥤ Y.carrier, F.IsEquivalence ∧
    ∃ braiding : F.Braided, letI := braiding
    F.Linear k ∧ ∃ i : Y.inclusion ≅ X.inclusion ⋙ F, i.hom.IsMonoidal

/-- Braided crossed categories modulo crossed braided equivalences. -/
abbrev CrossedClasses (k : Type u) (G : Type*) [Field k] [IsAlgClosed k] [Group G] :=
  Quot (Crossed.Equivalent.{v,w} (k := k) (G := G))

/-- Braided categories modulo braided equivalences respecting the marking. -/
abbrev MarkedClasses (k G : Type u) [Field k] [IsAlgClosed k] [Group G] :=
  Quot (Marked.Equivalent.{v,w} (k := k) (G := G))

variable [Fintype G] [NeZero (Fintype.card G : k)]

/-- The equivariantization with its canonical braided representation functor. -/
def Crossed.gauged (X : Crossed.{v,w} k G) : Marked.{v,w} k G := by
  let := X.crossing.gauging
  let := X.crossing.gaugedRepBraided
  let ff := gaugedRepFullyFaithful (k:=k) (G:=G) (C:=X.carrier)
  exact { carrier := EquivariantObject G X.carrier
          inclusion := gaugedRep k G X.carrier
          full := ff.full
          faithful := ff.faithful }

/-- Gauging descends to equivalence classes. -/
def equivariantize : CrossedClasses.{v,w} k G → MarkedClasses.{v,w} k G :=
  Quot.lift (fun X => Quot.mk _ X.gauged) (by
    rintro X Y ⟨e⟩
    exact Quot.sound e.exists_marked_equivalence)

end CatLib.Gauging
