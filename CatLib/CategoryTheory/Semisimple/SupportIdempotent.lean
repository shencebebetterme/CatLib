/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen, shence
Created: 2026-12-30 11:29:49 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import Mathlib.CategoryTheory.Adjunction.Basic
import CatLib.CategoryTheory.Semisimple.SimpleSubobjects

/-! # Projectors onto sets of simple constituents

For a semisimple abelian category the support projector is the unique
natural transformation acting by zero or identity on each simple. This
works for arbitrary division rings of endomorphisms. An additive functor
commutes with two such projectors precisely when all simple constituents
of each simple image agree on membership in the two supports.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits

/-- Commuting with natural endomorphisms of the two identity functors
is invariant under passage to an adjoint. -/
theorem CategoryTheory.Adjunction.map_end_iff {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G) (p : 𝟭 C ⟶ 𝟭 C) (q : 𝟭 D ⟶ 𝟭 D) :
    (∀ X, q.app (F.obj X) = F.map (p.app X)) ↔
      ∀ Y, p.app (G.obj Y) = G.map (q.app Y) := by
  constructor
  · intro h Y
    have eq : F.map (p.app (G.obj Y)) ≫ a.counit.app Y = a.counit.app Y ≫ q.app Y := by
      rw [← h]
      exact (q.naturality _).symm
    have t := a.homEquiv_naturality_left_square _ _ _ _ eq
    simpa only [Functor.id_obj,← a.homEquiv_symm_id,Equiv.apply_symm_apply,Category.comp_id,
      Category.id_comp] using t
  · intro h X
    have eq : p.app X ≫ a.unit.app X = a.unit.app X ≫ G.map (q.app (F.obj X)) := by
      rw [← h]
      exact (p.naturality _).symm
    have t := a.homEquiv_naturality_right_square _ _ _ _ eq
    simpa only [Functor.id_obj,← a.homEquiv_id,Equiv.symm_apply_apply,Category.comp_id,
      Category.id_comp] using t.symm

namespace CatLib.Semisimple
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section
variable {M : Type*} [Category* M] [Abelian M] (S : Set (SimpleClass M))
  (ss : ∀ m : M, IsFiniteSemisimple m)

/-- The natural projection is the identity on simple summands in `S` and
zero on the others. Its definition uses only semisimplicity. -/
def supportProjector : 𝟭 M ⟶ 𝟭 M :=
  Semisimple.extend (𝟭 M) (𝟭 M) ss (fun i => if i ∈ S then 𝟙 _ else 0) (by
    intro i j f
    by_cases hf : f = 0
    · simp [hf]
    let := isIso_of_hom_simple hf
    have eq : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
    subst j
    split <;> simp)

theorem supportProjector_rep (i : SimpleClass M) :
    (supportProjector S ss).app i.rep = if i ∈ S then 𝟙 _ else 0 := extend_rep ..

end

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (ss : ∀ X : C, IsFiniteSemisimple X) (S : Set (SimpleClass C))

theorem comp_supportProjector {X : C} (i : SimpleClass C) (f : i.rep ⟶ X) :
    f ≫ (supportProjector S ss).app X = if i ∈ S then f else 0 := by
  have h := (supportProjector S ss).naturality f
  change f ≫ _ = _ ≫ f at h
  rw [h, supportProjector_rep]
  split <;> simp

theorem supportProjector_idempotent :
    supportProjector S ss ≫ supportProjector S ss = supportProjector S ss := by
  ext X
  apply map_ext_simple (𝟭 C) (ss X)
  intro i f
  change f ≫ (supportProjector S ss).app X ≫ (supportProjector S ss).app X =
    f ≫ (supportProjector S ss).app X
  rw [← Category.assoc,comp_supportProjector]
  split
  · simp [comp_supportProjector, *]
  · simp

theorem supportProjector_eq_id_iff (X : C) :
    (supportProjector S ss).app X = 𝟙 X ↔ simpleSupport S X := by
  constructor
  · rintro h i ⟨f,hf⟩
    by_contra hn
    exact hf (by simpa [h,hn] using comp_supportProjector ss S i f)
  · intro h
    apply map_ext_simple (𝟭 C) (ss X)
    intro i f
    by_cases hf : f = 0
    · simp [hf]
    · simp [comp_supportProjector, h i ⟨f,hf⟩]

variable (tt : ∀ Y : D, IsFiniteSemisimple Y) (T : Set (SimpleClass D))
    (F : C ⥤ D) [F.Additive]

/-- Compatibility with the two supports is detected on simple constituents. -/
theorem map_supportProjector_iff :
    (∀ X, (supportProjector T tt).app (F.obj X) = F.map ((supportProjector S ss).app X)) ↔
      ∀ (i : SimpleClass C) (j : SimpleClass D), (∃ f : j.rep ⟶ F.obj i.rep, f ≠ 0) → (i ∈ S ↔ j ∈ T) := by
  constructor
  · rintro h i j ⟨f,hf⟩
    have e := comp_supportProjector tt T j f
    rw [h, supportProjector_rep] at e
    constructor
    · intro hi
      by_contra hj
      exact hf (by simpa [hi,hj] using e)
    · intro hj
      by_contra hi
      exact hf (by simpa [hi,hj] using e.symm)
  · intro h X
    apply map_ext_simple F (ss X)
    intro i f
    have onRep : (supportProjector T tt).app (F.obj i.rep) =
        F.map ((supportProjector S ss).app i.rep) := by
      apply map_ext_simple (𝟭 D) (tt _)
      intro j g
      change g ≫ _ = g ≫ _
      rw [comp_supportProjector, supportProjector_rep]
      by_cases nz : g = 0
      · simp [nz]
      · by_cases hi : i ∈ S <;> simp [← h i j ⟨g,nz⟩,hi]
    rw [show F.map f ≫ (supportProjector T tt).app (F.obj X) =
      (supportProjector T tt).app (F.obj i.rep) ≫ F.map f from
        (supportProjector T tt).naturality (F.map f), onRep, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map ((supportProjector S ss).naturality f).symm

/-- For a left adjoint, commuting with the projectors amounts to the
two adjoints preserving the designated supported objects. -/
theorem map_supportProjector_iff_of_adjunction {G : D ⥤ C} (a : F ⊣ G) :
    (∀ X, (supportProjector T tt).app (F.obj X) = F.map ((supportProjector S ss).app X)) ↔
      (∀ X, simpleSupport S X → simpleSupport T (F.obj X)) ∧
      (∀ Y, simpleSupport T Y → simpleSupport S (G.obj Y)) := by
  constructor
  · intro h
    constructor
    · intro X hx
      apply (supportProjector_eq_id_iff tt T _).mp
      rw [h,(supportProjector_eq_id_iff ss S _).mpr hx]
      exact F.map_id _
    · intro Y hy
      apply (supportProjector_eq_id_iff ss S _).mp
      rw [(a.map_end_iff _ _).mp h,(supportProjector_eq_id_iff tt T _).mpr hy]
      exact G.map_id _
  · rintro ⟨u,v⟩
    apply (map_supportProjector_iff ss S tt T F).mpr
    rintro i j ⟨f,hf⟩
    constructor
    · exact fun hi => u _ ((simpleSupport.rep_iff S i).mpr hi) j ⟨f,hf⟩
    · intro hj
      obtain ⟨r,hr⟩ := (tt _).simple_map_retract hf
      apply v _ ((simpleSupport.rep_iff T j).mpr hj) i
      refine ⟨a.homEquiv _ _ r, fun z => ?_⟩
      have y := (a.homEquiv _ _).symm_apply_apply r
      rw [z,a.homEquiv_symm_apply,F.map_zero,zero_comp] at y
      exact id_nonzero j.rep (by rw [← hr,← y,comp_zero])

end CatLib.Semisimple
