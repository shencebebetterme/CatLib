/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:09:31 +08:00
-/
module

public import CatLib.RepresentationTheory.PartitionDiagram.Through
public import CatLib.RepresentationTheory.PartitionDiagram.LongCycle
public import Mathlib.RepresentationTheory.Maschke

/-! # The permutation part of a partition algebra

A summand disjoint from shorter rows only sees permutation diagrams.
Maschke's theorem supplies an inner inverse in the group algebra, which
then gives an inner inverse on that summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.PartitionDiagram
open CategoryTheory
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {t : k}

theorem regular_group_algebra {G : Type} [Group G] [Finite G] [NeZero (Nat.card G : k)]
    (a : k[G]) : ∃ b : k[G], a * b * a = a := by
  let p := LinearMap.range (LinearMap.mulRight k[G] a)
  obtain ⟨r,hr⟩ := MonoidAlgebra.exists_leftInverse_of_injective p.subtype p.ker_subtype
  obtain ⟨b,hb⟩ := (r 1).property
  change b * a = (r 1).val at hb
  have e : a ∈ p := ⟨1,one_mul a⟩
  have fix : r a = ⟨a,e⟩ := DFunLike.congr_fun hr ⟨a,e⟩
  refine ⟨b,?_⟩
  rw [mul_assoc, hb]
  have eq := r.map_smul a 1
  rw [smul_eq_mul, mul_one, fix] at eq
  exact congrArg Subtype.val eq.symm

/-- Permutation wires, as a representation on a row. -/
def permutationWires (X : Row t) : Equiv.Perm X →* End X where
  toFun σ := End.of (relabel σ)
  map_one' := rfl
  map_mul' σ τ := by
    apply End.ext
    change relabel (τ.trans σ) = relabel τ ≫ relabel σ
    rw [relabel_comp]

def permutationAction (X : Row t) : k[Equiv.Perm X] →ₐ[k] End X :=
  MonoidAlgebra.lift k _ _ (permutationWires X)

variable {X : Row t} {V : DeligneRep t}

/-- Orthogonality to all shorter rows, in both directions. -/
def NewAt (V : DeligneRep t) (X : Row t) : Prop :=
  ∀ Y : Row t, Fintype.card Y < Fintype.card X →
    (∀ f : V ⟶ (rows t).obj Y, f = 0) ∧ (∀ g : (rows t).obj Y ⟶ V, g = 0)

def permMap (X : Row t) : k[Equiv.Perm X] →ₗ[k] ((rows t).obj X ⟶ (rows t).obj X) :=
  (rows t).mapLinearMap k ∘ₗ End.linearEquiv.toLinearMap ∘ₗ (permutationAction X).toLinearMap

theorem approx_permutation (h : NewAt V X) (r : Retract V ((rows t).obj X)) (f : X ⟶ X) :
    ∃ a : k[Equiv.Perm X],
      r.i ≫ permMap X a = r.i ≫ (rows t).map f ∧
      permMap X a ≫ r.r = (rows t).map f ≫ r.r := by
  induction f using hom_induction with
  | zero => exact ⟨0, by simp⟩
  | add _ _ i j =>
    obtain ⟨a,u,v⟩ := i
    obtain ⟨b,w,z⟩ := j
    exact ⟨a+b,by simp only [map_add, Functor.map_add, Preadditive.comp_add,
      Preadditive.add_comp, u,v,w,z,and_self]⟩
  | smul c f ih =>
    obtain ⟨a,u,v⟩ := ih
    exact ⟨c • a, by simp only [map_smul, Functor.map_smul, Linear.comp_smul,
      Linear.smul_comp, u,v,and_self]⟩
  | basis P =>
    rcases factor_diagram P with ⟨σ,rfl⟩ | ⟨Y,a,b,lt,e⟩
    · refine ⟨MonoidAlgebra.of k _ σ, ?_⟩
      have eq : permMap X (MonoidAlgebra.of k _ σ) = (rows t).map (relabel σ) := by
        change (rows t).map ((permutationAction X) _).asHom = _
        rw [permutationAction, MonoidAlgebra.lift_of]
        rfl
      rw [eq]
      exact ⟨rfl,rfl⟩
    · refine ⟨0, ?_⟩
      rw [e, Functor.map_comp, map_zero, ← Category.assoc r.i, (h Y lt).1 (r.i ≫ (rows t).map a),
        Category.assoc, (h Y lt).2 ((rows t).map b ≫ r.r)]
      simp

theorem regular_new [CharZero k] (h : NewAt V X) (r : Retract V ((rows t).obj X))
    (f : V ⟶ V) : ∃ g : V ⟶ V, f ≫ g ≫ f = f := by
  obtain ⟨F,hF⟩ := (rows t).map_surjective (r.r ≫ f ≫ r.i)
  obtain ⟨a,u,v⟩ := approx_permutation h r F
  rw [hF, ← Category.assoc, r.retract, Category.id_comp] at u
  rw [hF, Category.assoc, Category.assoc, r.retract, Category.comp_id] at v
  obtain ⟨b,hb⟩ := regular_group_algebra a
  have e : permMap X a ≫ permMap X b ≫ permMap X a = permMap X a := by
    have eq := congrArg (permMap X) hb
    change (rows t).map ((permutationAction X) (a*b*a)).asHom = _ at eq
    rw [map_mul, map_mul, End.mul_asHom, End.mul_asHom, Functor.map_comp, Functor.map_comp] at eq
    exact eq
  refine ⟨r.i ≫ permMap X b ≫ r.r, ?_⟩
  have q := congrArg (fun m => (r.i ≫ m) ≫ r.r) e
  rw [← Category.assoc r.i, u] at q
  simp only [Category.assoc, v, r.retract, Category.comp_id] at q
  simpa only [Category.assoc] using q

end CatLib.PartitionDiagram
