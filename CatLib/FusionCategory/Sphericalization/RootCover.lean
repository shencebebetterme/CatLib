/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:00:59 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.QuarterCover
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The cyclic root subcategory of the pivotal cover

For a pivotal pair `(X, φ)`, the phase `q = φ ≫ j⁻¹` compares its lift with the
fixed balanced comparison. Requiring `q ^ (2 * N) = 1` allows all `2N` possible
scalar lifts of a simple. Its square is multiplicative.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootCover

open CategoryTheory MonoidalCategory FusionCenter
open BalancedCover (comparison)
open QuarterCover (phase phase_lift)
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable {N : ℕ} [NeZero N]
local notation "j" => comparison (C := C)

/-- Objects of the root subcategory are pivotal pairs of phase order dividing `2N`. -/
structure Cover (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (N : ℕ) [NeZero N] where
  obj : C
  lift : obj ≅ (doubleDual C).obj obj
  order : End.of (phase lift) ^ (2 * N) = 1

/-- The corresponding object of the pivotal cover. -/
def pair (A : Cover C N) : PivotalPair C := ⟨A.obj, A.lift⟩

instance : Category (Cover C N) where
  Hom A B := pair A ⟶ pair B
  id A := 𝟙 (pair A)
  comp f g := CategoryStruct.comp (obj := PivotalPair C) f g
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- Forget the choice of lift, retaining the underlying intertwiner. -/
def forget (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (N : ℕ) [NeZero N] :
    Cover C N ⥤ C where
  obj A := A.obj
  map f := f.1

instance : (forget C N).Faithful where map_injective := Subtype.ext

/-- An isomorphism downstairs commuting with the lifts gives one upstairs. -/
def isoMk {A B : Cover C N} (e : A.obj ≅ B.obj)
    (h : e.hom ≫ B.lift.hom = A.lift.hom ≫ (doubleDual C).map e.hom) : A ≅ B :=
  let d := PivotalPair.isoMk (X := pair A) (Y := pair B) e h
  ⟨d.hom, d.inv, d.hom_inv_id, d.inv_hom_id⟩

/-- Intertwining the lifts amounts to commuting with their phases. -/
theorem hom_iff {A B : Cover C N} (f : A.obj ⟶ B.obj) :
    f ≫ B.lift.hom = A.lift.hom ≫ (doubleDual C).map f ↔
      f ≫ phase B.lift = phase A.lift ≫ f := by
  have hn : f ≫ (j).hom.app B.obj = (j).hom.app A.obj ≫ (doubleDual C).map f :=
    (j).hom.naturality f
  rw [← cancel_mono ((j).hom.app B.obj), Category.assoc, phase_lift, Category.assoc,
    hn, ← Category.assoc, phase_lift]

/-- A finite-order endomorphism specifies a lift. -/
def ofPhase (X : C) (q : End X) (hq : q ^ (2 * N) = 1) : Cover C N where
  obj := X
  lift := by
    have h : IsUnit q := by
      let k := 2 * N - 1
      have hk : k + 1 = 2 * N := Nat.sub_add_cancel (by have := NeZero.pos N; omega)
      exact ⟨⟨q, q ^ k, by rw [← pow_succ', hk, hq], by rw [← pow_succ, hk, hq]⟩, rfl⟩
    letI := (isUnit_iff_isIso q).mp h
    exact asIso q.asHom ≪≫ (j).app X
  order := by
    change End.of ((q.asHom ≫ (j).hom.app X) ≫ (j).inv.app X) ^ (2 * N) = 1
    simpa using hq

@[simp] theorem ofPhase_phase (X : C) (q : End X) (hq) :
    phase (ofPhase (N := N) X q hq).lift = q.asHom := by
  change (q.asHom ≫ (j).hom.app X) ≫ (j).inv.app X = q.asHom
  simp

/-- The normalized lifts lie in every root subcategory. -/
def normalized (N : ℕ) [NeZero N] (A : BalancedCover.Cover C) : Cover C N where
  obj := A.obj
  lift := A.lift.1
  order := by
    have e : End.of (phase A.lift.1) ^ 2 = 1 := by
      rw [pow_two]
      exact End.ext (SphericalCover.involution_sq j A)
    rw [pow_mul, e, one_pow]

/-- The uniform lift with phase `z` on the object `X`. -/
def uniform (z : rootsOfUnity (2 * N) ℂ) (X : C) : Cover C N :=
  ofPhase X ((z.val.val : ℂ) • (1 : End X)) (by
    have ez : z.val.val ^ (2 * N) = 1 := (mem_rootsOfUnity' ..).mp z.property
    rw [smul_pow, ez, one_smul, one_pow])

@[simp] theorem uniform_phase (z : rootsOfUnity (2 * N) ℂ) (X : C) :
    phase (uniform z X).lift = z.val.val • 𝟙 X :=
  ofPhase_phase ..

theorem uniform_component (z : rootsOfUnity (2 * N) ℂ) (X : C) :
    (uniform z X).lift.hom = z.val.val • (j).hom.app X := by
  rw [← phase_lift, uniform_phase]
  exact (Linear.smul_comp ..).trans (congrArg _ (Category.id_comp _))

/-- The intertwiners are a linear subspace of the morphisms downstairs. -/
def homSubmodule (A B : Cover C N) : Submodule ℂ (A.obj ⟶ B.obj) where
  carrier := {f | f ≫ B.lift.hom = A.lift.hom ≫ (doubleDual C).map f}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [Preadditive.add_comp, Functor.map_add, Preadditive.comp_add, hf, hg]
  smul_mem' r f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [Functor.map_smul, Linear.comp_smul, Linear.smul_comp, hf]

instance : Preadditive (Cover C N) where
  homGroup A B := inferInstanceAs (AddCommGroup (homSubmodule A B))
  add_comp _ _ _ f g h := Subtype.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
  comp_add _ _ _ f g h := Subtype.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)

instance : Linear ℂ (Cover C N) where
  homModule A B := inferInstanceAs (Module ℂ (homSubmodule A B))
  smul_comp _ _ _ r f g := Subtype.ext (Linear.smul_comp _ _ _ r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (Linear.comp_smul _ _ _ f.1 r g.1)

instance : (forget C N).Additive where map_add := by intros; rfl
instance : (forget C N).Linear ℂ where map_smul := by intros; rfl

end CatLib.RootCover
