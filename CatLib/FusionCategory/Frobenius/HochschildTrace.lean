/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:09:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HochschildRotation
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The trace quotient of free bimodules

Equation (3.1) in a category with rotation on invariants. Given a left
module M, the trace quotient on M ⊗ B is isomorphic to the invariant
vectors of M. Rotation followed by the action gives the forward map.
The inverse inserts a unit on the right. In particular, taking M = B ⊗ V
computes the trace quotient of the free bimodule B ⊗ V ⊗ B.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Trace
variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {M : C}

/-- Append the unit on the right. -/
def insert (M : C) : M ⟶ M ⊗ B := (ρ_ M).inv ≫ M ◁ η[B]

theorem insert_right (M : C) : insert B M ▷ B ≫ right B M = 𝟙 _ := by
  unfold insert right
  calc
    _ = 𝟙 (M ⊗ B) ⊗≫ M ◁ (η[B] ▷ B ≫ μ[B]) := by monoidal
    _ = _ := by rw [MonObj.one_mul]; monoidal

theorem insert_left (l : B ⊗ M ⟶ M) : l ≫ insert B M = B ◁ insert B M ≫ extend B l := by
  unfold insert extend
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange]
  monoidal

/-- The left action on the free left module on V. -/
def freeLeft (V : C) : B ⊗ (B ⊗ V) ⟶ B ⊗ V := (α_ B B V).inv ≫ μ[B] ▷ V

theorem freeLeft_one (V : C) : η[B] ▷ (B ⊗ V) ≫ freeLeft B V = (λ_ _).hom := by
  unfold freeLeft
  calc
    _ = 𝟙 _ ⊗≫ (η[B] ▷ B ≫ μ[B]) ▷ V := by monoidal
    _ = _ := by rw [MonObj.one_mul]; monoidal

theorem freeLeft_assoc (V : C) : μ[B] ▷ (B ⊗ V) ≫ freeLeft B V =
    (α_ _ _ _).hom ≫ B ◁ freeLeft B V ≫ freeLeft B V := by
  have h := congrArg (fun g ↦ (α_ (B ⊗ B) B V).inv ≫ g ▷ V) (MonObj.mul_assoc B)
  unfold freeLeft
  convert h using 1 <;> monoidal

namespace Rotation
variable [Preadditive C] {k : Type*} [Field k] [Linear k C] (p : Rotation k C)

theorem cyclic_insert {l : B ⊗ M ⟶ M} (u : η[B] ▷ M ≫ l = (λ_ M).hom)
    (x : 𝟙_ C ⟶ M) : cyclic B p l (x ≫ insert B M) = x := by
  have hx : x ≫ insert B M = pair x η[B] := by
    rw [insert, pair, tensorHom_def]
    monoidal
  rw [cyclic_apply, hx, p.onPair, pair, tensorHom_def', Category.assoc, Category.assoc, u]
  monoidal

/-- The difference of the two actions on invariants, with the left
action applied after pivotal rotation of the last factor to the front. -/
def traceRelation (l : B ⊗ M ⟶ M) (r : M ⊗ B ⟶ M) :
    (𝟙_ C ⟶ M ⊗ B) →ₗ[k] (𝟙_ C ⟶ M) :=
  Linear.rightComp k (𝟙_ C) r - cyclic B p l

abbrev traceSpace (l : B ⊗ M ⟶ M) (r : M ⊗ B ⟶ M) :=
  (𝟙_ C ⟶ M) ⧸ LinearMap.range (traceRelation B p l r)

/-- The key relation identifies any invariant on M ⊗ B with the class
of its cyclic contraction tensored with the unit. -/
theorem trace_insert (l : B ⊗ M ⟶ M) (f : 𝟙_ C ⟶ M ⊗ B) :
    traceRelation B p (extend B l) (right B M) (f ≫ insert B M ▷ B) =
      f - cyclic B p l f ≫ insert B M := by
  change (f ≫ insert B M ▷ B) ≫ right B M -
    cyclic B p (extend B l) (f ≫ insert B M ▷ B) = _
  rw [Category.assoc, insert_right, Category.comp_id, cyclic_map B p (insert_left B l)]

/-- Rotation and the left module action compute the trace quotient
of a bimodule obtained by adjoining a free right factor. -/
def traceEquiv (l : B ⊗ M ⟶ M) (u : η[B] ▷ M ≫ l = (λ_ M).hom)
    (h : μ[B] ▷ M ≫ l = (α_ _ _ _).hom ≫ B ◁ l ≫ l) :
    traceSpace B p (extend B l) (right B M) ≃ₗ[k] (𝟙_ C ⟶ M) := by
  let S := LinearMap.range (traceRelation B p (extend B l) (right B M))
  have desc : S ≤ LinearMap.ker (cyclic B p l) := by
    rintro _ ⟨f, rfl⟩
    change cyclic B p l (f ≫ right B M - cyclic B p (extend B l) f) = 0
    rw [map_sub, cyclic_cyclic B p h, sub_self]
  refine LinearEquiv.ofLinearMap (S.liftQ (cyclic B p l) desc)
    (S.mkQ.comp (Linear.rightComp k (𝟙_ C) (insert B M))) ?_ ?_
  · ext x
    exact cyclic_insert B p u x
  · apply LinearMap.ext
    intro y
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective S y
    symm
    apply (Submodule.Quotient.eq S).mpr
    exact ⟨f ≫ insert B M ▷ B, trace_insert B p l f⟩

/-- Formula (3.1), for arbitrary algebra and middle object. -/
def freeTraceEquiv (V : C) :
    traceSpace B p (extend B (freeLeft B V)) (right B (B ⊗ V)) ≃ₗ[k] (𝟙_ C ⟶ B ⊗ V) :=
  traceEquiv B p (freeLeft B V) (freeLeft_one B V) (freeLeft_assoc B V)

end Rotation

end Trace

section Bimodules

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {M : C}

/-- Adjoin a free right factor to a left module. -/
def freeRightBimod (l : B ⊗ M ⟶ M) (u : η[B] ▷ M ≫ l = (λ_ M).hom)
    (h : μ[B] ▷ M ≫ l = (α_ _ _ _).hom ≫ B ◁ l ≫ l) :
    Bimod (Mon.mk B) (Mon.mk B) where
  X := M ⊗ B
  actLeft := extend B l
  one_actLeft := by
    change η[B] ▷ (M ⊗ B) ≫ extend B l = _
    unfold extend
    calc
      _ = 𝟙 _ ⊗≫ (η[B] ▷ M ≫ l) ▷ B := by monoidal
      _ = _ := by rw [u]; monoidal
  left_assoc := extend_assoc B h
  actRight := right B M
  actRight_one := by
    change (M ⊗ B) ◁ η[B] ≫ right B M = _
    unfold right
    calc
      _ = 𝟙 _ ⊗≫ M ◁ (B ◁ η[B] ≫ μ[B]) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  right_assoc := by
    change (M ⊗ B) ◁ μ[B] ≫ right B M =
      (α_ (M ⊗ B) B B).inv ≫ right B M ▷ B ≫ right B M
    rw [← right_assoc B M]
    unfold right
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  middle_assoc := by
    change extend B l ▷ B ≫ right B M =
      (α_ B (M ⊗ B) B).hom ≫ B ◁ right B M ≫ extend B l
    rw [← extend_right B l]
    unfold extend
    rw [Category.assoc, Iso.hom_inv_id_assoc]

/-- The bimodule with underlying object (B ⊗ V) ⊗ B. -/
def freeBimod (V : C) : Bimod (Mon.mk B) (Mon.mk B) :=
  freeRightBimod B (freeLeft B V) (freeLeft_one B V) (freeLeft_assoc B V)

namespace Rotation
variable [Preadditive C] {k : Type*} [Field k] [Linear k C] (p : Rotation k C)
    {P Q : Bimod (Mon.mk B) (Mon.mk B)}

/-- Bimodule maps carry the trace relations to trace relations. -/
theorem traceRelation_map (g : P ⟶ Q) (x : 𝟙_ C ⟶ P.X ⊗ B) :
    traceRelation B p P.actLeft P.actRight x ≫ g.hom =
      traceRelation B p Q.actLeft Q.actRight (x ≫ g.hom ▷ B) := by
  change (x ≫ P.actRight - cyclic B p P.actLeft x) ≫ g.hom =
    (x ≫ g.hom ▷ B) ≫ Q.actRight - cyclic B p Q.actLeft (x ≫ g.hom ▷ B)
  rw [Preadditive.sub_comp, Category.assoc, g.right_act_hom,
    cyclic_map B p g.left_act_hom, Category.assoc]

/-- The induced linear map between trace quotients. -/
def traceMap (g : P ⟶ Q) : traceSpace B p P.actLeft P.actRight →ₗ[k]
    traceSpace B p Q.actLeft Q.actRight :=
  Submodule.mapQ _ _ (Linear.rightComp k (𝟙_ C) g.hom) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x ≫ g.hom ▷ B, (traceRelation_map B p g x).symm⟩)

@[simp]
theorem traceMap_mk (g : P ⟶ Q) (x : 𝟙_ C ⟶ P.X) :
    traceMap B p g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x ≫ g.hom) := rfl

/-- Trace quotient as a functor on bimodules. -/
def traceFunctor : Bimod (Mon.mk B) (Mon.mk B) ⥤ ModuleCat k where
  obj M := ModuleCat.of k (traceSpace B p M.actLeft M.actRight)
  map g := ModuleCat.ofHom (traceMap B p g)
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
      (LinearMap.range (traceRelation B p M.actLeft M.actRight)) y
    change Submodule.Quotient.mk (x ≫ 𝟙 M.X) = Submodule.Quotient.mk x
    rw [Category.comp_id]
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
      (LinearMap.range (traceRelation B p M.actLeft M.actRight)) y
    change Submodule.Quotient.mk (x ≫ f.hom ≫ g.hom) =
      Submodule.Quotient.mk ((x ≫ f.hom) ≫ g.hom)
    rw [Category.assoc]

/-- The bundled form of (3.1) on a free bimodule. -/
abbrev traceFunctor_free (V : C) :
    (traceFunctor B p).obj (freeBimod B V) ≃ₗ[k] (𝟙_ C ⟶ B ⊗ V) := freeTraceEquiv B p V

/-- Rotation of the last B to the front followed by multiplication. -/
theorem traceFunctor_free_apply (V : C) (x : 𝟙_ C ⟶ (B ⊗ V) ⊗ B) :
    traceFunctor_free B p V (Submodule.Quotient.mk x) = cyclic B p (freeLeft B V) x := rfl

theorem traceFunctor_free_symm_apply (V : C) (x : 𝟙_ C ⟶ B ⊗ V) :
    (traceFunctor_free B p V).symm x = Submodule.Quotient.mk (x ≫ insert B _) := rfl

/-- How an arbitrary bimodule map between free terms acts in the
coordinates of (3.1). In particular it need not act on the middle
object alone. -/
theorem traceFunctor_free_map {V W : C} (f : freeBimod B V ⟶ freeBimod B W)
    (x : 𝟙_ C ⟶ B ⊗ V) :
    traceFunctor_free B p W
      ((traceFunctor B p).map f ((traceFunctor_free B p V).symm x)) =
        cyclic B p (freeLeft B W) ((x ≫ insert B _) ≫ f.hom) := rfl

end Rotation

end Bimodules

/-! ## Specialization to the original pivotal category -/

section Trace
variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {M : C}

variable [RightRigidCategory C] (p : PivotalStructure C)

theorem cyclic_insert {l : B ⊗ M ⟶ M} (u : η[B] ▷ M ≫ l = (λ_ M).hom)
    (x : 𝟙_ C ⟶ M) : cyclic B p l (x ≫ insert B M) = x := by
  have hx : x ≫ insert B M = pair x η[B] := by
    rw [insert, pair, tensorHom_def]
    monoidal
  rw [cyclic, hx, rotate_pair, pair, tensorHom_def', Category.assoc, Category.assoc, u]
  monoidal

variable [Preadditive C] [MonoidalPreadditive C] (k : Type*) [Field k]
    [Linear k C] [MonoidalLinear k C]

/-- The last face, as a linear map. -/
def cyclicLinear (l : B ⊗ M ⟶ M) : (𝟙_ C ⟶ M ⊗ B) →ₗ[k] (𝟙_ C ⟶ M) where
  toFun := cyclic B p l
  map_add' := cyclic_add p B l
  map_smul' := cyclic_smul p B k l

abbrev traceRelation := Rotation.traceRelation B (M := M) (pivotalRotation k p)
abbrev traceSpace := Rotation.traceSpace B (M := M) (pivotalRotation k p)
abbrev traceEquiv := Rotation.traceEquiv B (M := M) (pivotalRotation k p)
abbrev freeTraceEquiv := Rotation.freeTraceEquiv B (pivotalRotation k p)

theorem trace_insert (l : B ⊗ M ⟶ M) (f : 𝟙_ C ⟶ M ⊗ B) :
    traceRelation B p k (extend B l) (right B M) (f ≫ insert B M ▷ B) =
      f - cyclic B p l f ≫ insert B M :=
  Rotation.trace_insert B (pivotalRotation k p) l f

variable {P Q : Bimod (Mon.mk B) (Mon.mk B)}

/-- Bimodule maps carry the trace relations to trace relations. -/
theorem traceRelation_map (g : P ⟶ Q) (x : 𝟙_ C ⟶ P.X ⊗ B) :
    traceRelation B p k P.actLeft P.actRight x ≫ g.hom =
      traceRelation B p k Q.actLeft Q.actRight (x ≫ g.hom ▷ B) := by
  exact Rotation.traceRelation_map B (pivotalRotation k p) g x

abbrev traceMap (g : P ⟶ Q) := Rotation.traceMap B (pivotalRotation k p) g

@[simp]
theorem traceMap_mk (g : P ⟶ Q) (x : 𝟙_ C ⟶ P.X) :
    traceMap B p k g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (x ≫ g.hom) := rfl

abbrev traceFunctor := Rotation.traceFunctor B (pivotalRotation k p)

/-- The bundled form of (3.1) on a free bimodule. -/
abbrev traceFunctor_free (V : C) :
    (traceFunctor B p k).obj (freeBimod B V) ≃ₗ[k] (𝟙_ C ⟶ B ⊗ V) := freeTraceEquiv B p k V

/-- Rotation of the last B to the front followed by multiplication. -/
theorem traceFunctor_free_apply (V : C) (x : 𝟙_ C ⟶ (B ⊗ V) ⊗ B) :
    traceFunctor_free B p k V (Submodule.Quotient.mk x) = cyclic B p (freeLeft B V) x := rfl

theorem traceFunctor_free_symm_apply (V : C) (x : 𝟙_ C ⟶ B ⊗ V) :
    (traceFunctor_free B p k V).symm x = Submodule.Quotient.mk (x ≫ insert B _) := rfl

/-- How an arbitrary bimodule map between free terms acts in the
coordinates of (3.1). In particular it need not act on the middle
object alone. -/
theorem traceFunctor_free_map {V W : C} (f : freeBimod B V ⟶ freeBimod B W)
    (x : 𝟙_ C ⟶ B ⊗ V) :
    traceFunctor_free B p k W
      ((traceFunctor B p k).map f ((traceFunctor_free B p k V).symm x)) =
        cyclic B p (freeLeft B W) ((x ≫ insert B _) ≫ f.hom) := rfl

end Trace

end CatLib.Frobenius.Hochschild
