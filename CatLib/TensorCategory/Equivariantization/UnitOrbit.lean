/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:09:41 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.SimpleCarrier
public import CatLib.TensorCategory.Equivariantization.FPDim
public import CatLib.TensorCategory.Semisimple.UnitDecomposition

/-! # Simplicity of the equivariant unit (correction to EGNO §4.15)

A simple summand of the unit occurs exactly once. An equivariant subobject
containing it also contains all its translates. Conversely, each orbit cuts
out an equivariant projector. The group itself may be infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits MonoidalCategory CategoricalGroupAction
open scoped Classical

attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C]
    {n : ℕ} {V : Fin n → C}

private abbrev incl (e : 𝟙_ C ≅ ⨁ V) (i : Fin n) := biproduct.ι V i ≫ e.inv

private theorem incl_ne (e : 𝟙_ C ≅ ⨁ V) (hV : ∀ i, Simple (V i)) (i : Fin n) :
    incl e i ≠ 0 := by
  have : Simple (V i) := hV i
  exact fun h => Simple.not_isZero (V i) (IsZero.of_mono_eq_zero _ h)

private theorem ext_incl (e : 𝟙_ C ≅ ⨁ V) {Z : C} {a b : 𝟙_ C ⟶ Z}
    (h : ∀ i, incl e i ≫ a = incl e i ≫ b) : a = b := by
  apply (cancel_epi e.inv).mp
  apply biproduct.hom_ext'
  intro i
  simpa only [incl, Category.assoc] using h i

/-- Orthogonality of different unit summands forces each simple inclusion to
factor through a single coordinate, by an isomorphism. -/
private theorem one_coordinate (e : 𝟙_ C ≅ ⨁ V) (hV : ∀ i, Simple (V i))
    {X : C} [Simple X] {f : X ⟶ 𝟙_ C} (hf : f ≠ 0) :
    ∃ i, ∃ u : X ≅ V i, f = u.hom ≫ incl e i := by
  obtain ⟨i, hi⟩ : ∃ i, f ≫ e.hom ≫ biproduct.π V i ≠ 0 := by
    by_contra! h
    apply hf
    apply (cancel_mono e.hom).mp
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, h, zero_comp, zero_comp]
  let u := f ≫ e.hom ≫ biproduct.π V i
  have : Simple (V i) := hV i
  have : IsIso u := isIso_of_hom_simple hi
  refine ⟨i, asIso u, ?_⟩
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro j
  by_cases eq : i = j
  · subst j
    simp [u, incl]
  · have z := tensorUnit_summands_orthogonal e eq (inv u ≫ f ≫ e.hom ≫ biproduct.π V j)
    have z' : f ≫ e.hom ≫ biproduct.π V j = 0 :=
      (cancel_epi (inv u)).mp (by simpa only [comp_zero] using z)
    simp [incl, biproduct.ι_π_ne V eq, z']

/-- The summand labels form one nonempty orbit. We specify the action by
isomorphism of translates, so the criterion does not depend on representatives. -/
def TransitiveOnSummands (G : Type*) [Group G] [CategoricalGroupAction G C]
    (V : Fin n → C) : Prop :=
  Nonempty (Fin n) ∧ ∀ i j, ∃ g : G, Nonempty (V j ≅ (act C g).obj (V i))

private abbrev U (G C : Type*) [Group G] [Category* C] [MonoidalCategory C]
    [CategoricalGroupAction G C] [MonoidalGroupAction G C] := 𝟙_ (EquivariantObject G C)

section Converse
variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]

include k in
/-- If the action on simple summands is transitive, every nonzero equivariant
subobject of the unit contains every summand. -/
theorem simpleUnit_of_transitive (e : 𝟙_ C ≅ ⨁ V) (hV : ∀ i, Simple (V i))
    (ht : TransitiveOnSummands G V) : Simple (𝟙_ (EquivariantObject G C)) := by
  constructor
  intro Y m hm
  have mono : Mono m.hom := (forget G C).map_mono m
  constructor
  · intro hi hz
    apply incl_ne e hV ht.1.some
    have z : IsZero (U G C) := IsZero.of_epi_eq_zero m hz
    exact ((forget G C).map_isZero z).eq_zero_of_tgt _
  · intro nz
    have nzy : ¬ IsZero Y.obj := fun z => nz (Hom.ext (z.eq_zero_of_src _))
    obtain ⟨X, sx, a, ma⟩ := (LocallyFinite.finite_length (k := k) Y.obj).exists_simple_mono nzy
    have nz' : a ≫ m.hom ≠ 0 := fun h => Simple.not_isZero X (IsZero.of_mono_eq_zero _ h)
    obtain ⟨i, u, hu⟩ := one_coordinate e hV nz'
    -- Translate the chosen simple subobject to hit every coordinate of the unit.
    have epi : Epi m.hom := by
      constructor
      intro Z f p hp
      apply ext_incl e
      intro j
      obtain ⟨g, ⟨v⟩⟩ := ht.2 i j
      let b : V j ⟶ Y.obj := v.hom ≫ (act C g).map (u.inv ≫ a) ≫ (Y.u g).hom
      have : Simple (V j) := hV j
      have nzb : b ≫ m.hom ≠ 0 := fun h => Simple.not_isZero (V j) (IsZero.of_mono_eq_zero _ h)
      obtain ⟨l, w, hw⟩ := one_coordinate e hV nzb
      have jl : j = l := by
        by_contra ne
        exact Simple.not_isZero (V j) (IsZero.of_mono_eq_zero w.hom
          (tensorUnit_summands_orthogonal e ne w.hom))
      subst l
      apply (cancel_epi w.hom).mp
      rw [← Category.assoc, ← hw, Category.assoc, hp, ← Category.assoc, hw, Category.assoc]
    have : IsIso ((forget G C).map m) := isIso_of_mono_of_epi m.hom
    exact isIso_of_reflects_iso m (forget G C)

end Converse

private def Orbit (G : Type*) [Group G] [CategoricalGroupAction G C] (X Y : C) : Prop :=
  ∃ g : G, Nonempty (Y ≅ (act C g).obj X)

omit [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] in
private theorem orbit_shift {X Y Z : C} (g : G) (u : (act C g).obj Y ≅ Z) :
    Orbit G X Z ↔ Orbit G X Y := by
  constructor
  · rintro ⟨h, ⟨v⟩⟩
    refine ⟨g⁻¹ * h, ⟨?_⟩⟩
    exact ((oneIso G C).app Y).symm ≪≫
      eqToIso (by simp) ≪≫ ((mulIso C g⁻¹ g).app Y).symm ≪≫
      (act C g⁻¹).mapIso (u ≪≫ v) ≪≫ (mulIso C g⁻¹ h).app X
  · rintro ⟨h, ⟨v⟩⟩
    exact ⟨g * h, ⟨u.symm ≪≫ (act C g).mapIso v ≪≫ (mulIso C g h).app X⟩⟩

private theorem mapped_ext (e : 𝟙_ C ≅ ⨁ V) (g : G)
    {a b : (act C g).obj (𝟙_ C) ⟶ 𝟙_ C}
    (h : ∀ i, (act C g).map (incl e i) ≫ a = (act C g).map (incl e i) ≫ b) :
    a = b := by
  let u := (Functor.Monoidal.εIso (act C g)).hom
  apply (cancel_mono u).mp
  obtain ⟨x, hx⟩ := (act C g).map_surjective (a ≫ u)
  obtain ⟨y, hy⟩ := (act C g).map_surjective (b ≫ u)
  suffices x = y by rw [← hx, ← hy, this]
  apply ext_incl e
  intro i
  apply (act C g).map_injective
  rw [(act C g).map_comp (incl e i) x, (act C g).map_comp (incl e i) y, hx, hy,
    ← Category.assoc, h, Category.assoc]

/-- Each orbit in the unit gives an equivariant projector. This argument
does not invoke induction and so needs no finiteness assumption on G. -/
private theorem orbit_projector (e : 𝟙_ C ≅ ⨁ V) (hV : ∀ i, Simple (V i)) (i : Fin n) :
    ∃ p : U G C ⟶ U G C, ∀ j,
      incl e j ≫ p.hom = if Orbit G (V i) (V j) then incl e j else 0 := by
  let p := e.hom ≫ biproduct.desc (fun j => if Orbit G (V i) (V j) then incl e j else 0)
  have col (j : Fin n) :
      incl e j ≫ p = if Orbit G (V i) (V j) then incl e j else 0 := by
    simp [incl, p]
  refine ⟨⟨p, ?_⟩, col⟩
  intro g
  apply mapped_ext e g
  intro j
  have : Simple (V j) := hV j
  have : Simple ((act C g).obj (V j)) := simple_obj _ _
  obtain ⟨l, w, hw⟩ := one_coordinate e hV
    (act_comp_u_ne_zero (Y := U G C) (incl_ne e hV j) g)
  rw [← Category.assoc, hw, Category.assoc, col, ← Category.assoc,
    ← (act C g).map_comp, col, orbit_shift g w]
  split
  · exact hw.symm
  · rw [comp_zero, (act C g).map_zero, zero_comp]

/-- A simple equivariant unit has a single nonempty orbit of simple summands. -/
theorem transitive_of_simpleUnit (e : 𝟙_ C ≅ ⨁ V) (hV : ∀ i, Simple (V i))
    [Simple (𝟙_ (EquivariantObject G C))] : TransitiveOnSummands G V := by
  constructor
  · by_contra! h
    apply id_nonzero (U G C)
    apply Hom.ext
    apply ext_incl e
    intro i
    exact isEmptyElim i
  · intro i j
    obtain ⟨p, hp⟩ := orbit_projector (G := G) e hV i
    have self : Orbit G (V i) (V i) := ⟨1, ⟨((oneIso G C).app (V i)).symm⟩⟩
    have nz : p ≠ 0 := by
      intro z
      have t := hp i
      rw [z, zero_hom, comp_zero, ite_eq_left self] at t
      exact incl_ne e hV i t.symm
    have := isIso_of_hom_simple nz
    have : IsIso p.hom := (forget G C).map_isIso p
    change Orbit G (V i) (V j)
    by_contra h
    apply incl_ne e hV j
    apply (cancel_mono p.hom).mp
    simp only [hp j, h, ↓reduceIte, zero_comp]

/-- The corrected simple-unit criterion in §4.15 for an arbitrary acting group.
Any decomposition into simple summands may be used. -/
theorem simpleUnit_iff_transitive (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
    (e : 𝟙_ C ≅ ⨁ V) (hV : ∀ i, Simple (V i)) :
    Simple (𝟙_ (EquivariantObject G C)) ↔ TransitiveOnSummands G V :=
  ⟨fun _ => transitive_of_simpleUnit e hV, simpleUnit_of_transitive k e hV⟩

end CatLib.EquivariantObject

namespace CatLib.EquivariantObject
open CategoryTheory Limits MonoidalCategory CategoricalGroupAction
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k G C : Type*) [Field k] [Group G] [Category* C] [CategoricalGroupAction G C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsMultitensorCategory k C] [TensorGroupAction k G C]

/-- Equivariantization preserves the multitensor axioms without a hypothesis on
the orbits of the unit. -/
theorem isMultitensorCategory : IsMultitensorCategory k (EquivariantObject G C) := by
  let := locallyFiniteOfAction k G C
  exact {}

omit [RigidCategory C] [MonoidalPreadditive C] [IsMultitensorCategory k C] in
/-- The forgetful functor is tensor even for a nonsimple unit. -/
theorem forget_isTensorFunctor : IsTensorFunctor k (forget G C) where
  exactSeq := fun _ h => h.map_of_exact _

/-- Over the algebraically closed ground field of EGNO, the scalar condition
on the equivariant unit is equivalent to transitivity on the simple summands. -/
theorem isTensorCategory_iff_transitive [IsAlgClosed k] {n : ℕ} {V : Fin n → C}
    (e : 𝟙_ C ≅ ⨁ V) (hV : ∀ i, Simple (V i)) :
    IsTensorCategory k (EquivariantObject G C) ↔ TransitiveOnSummands G V := by
  let := isMultitensorCategory k G C
  rw [← simpleUnit_iff_transitive k e hV]
  constructor
  · intro _
    exact RingCategory.simpleUnit k
  · intro hs
    exact { (inferInstance : IsMultitensorCategory k (EquivariantObject G C)) with
      unit_scalars := split_of_isAlgClosed _ k _ }

end CatLib.EquivariantObject
