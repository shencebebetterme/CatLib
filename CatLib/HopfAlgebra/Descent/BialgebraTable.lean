/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:16:28 +08:00
-/
module

public import CatLib.AlgebraicGeometry.DenseSpecialization
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.FiniteType

/-! # Specializing isomorphisms of finite bialgebra tables

An isomorphism is witnessed by a matrix and its inverse satisfying
the multiplication, unit, comultiplication and counit equations. All
six identities commute with scalar maps. This is the algebraic system
used for the Hopf-algebra case of EGNO 9.1.8.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarDescent

/-- Structure constants relative to a fixed basis index set. -/
structure BialgebraTable (ι R : Type*) where
  unit : ι → R
  mul : ι → ι → ι → R
  counit : ι → R
  comul : ι → ι → ι → R

namespace BialgebraTable
variable {ι R T U : Type*} [CommRing R] [CommRing T] [CommRing U]

/-- Apply a change of scalars entrywise. -/
def map (x : BialgebraTable ι R) (f : R →+* T) : BialgebraTable ι T where
  unit i := f (x.unit i)
  mul i j l := f (x.mul i j l)
  counit i := f (x.counit i)
  comul i j l := f (x.comul i j l)

theorem map_map (x : BialgebraTable ι R) (f : R →+* T) (g : T →+* U) :
    (x.map f).map g = x.map (g.comp f) := rfl

variable [Fintype ι] [DecidableEq ι]

/-- The image of basis vector i has coefficients u i j in the target.
The inverse matrix is included so all the equations are polynomial. -/
structure IsIso (x y : BialgebraTable ι R) (u v : ι → ι → R) : Prop where
  left (i j) : ∑ a, u i a * v a j = if i = j then 1 else 0
  right (i j) : ∑ a, v i a * u a j = if i = j then 1 else 0
  unit (i) : ∑ a, x.unit a * u a i = y.unit i
  mul (i j l) : ∑ a, x.mul i j a * u a l =
    ∑ a, ∑ b, u i a * (u j b * y.mul a b l)
  counit (i) : ∑ a, u i a * y.counit a = x.counit i
  comul (i j l) : ∑ a, u i a * y.comul a j l =
    ∑ a, ∑ b, x.comul i a b * (u a j * u b l)

variable {x y : BialgebraTable ι R} {u v : ι → ι → R}

theorem IsIso.map (h : IsIso x y u v) (f : R →+* T) :
    IsIso (x.map f) (y.map f) (fun i j => f (u i j)) (fun i j => f (v i j)) where
  left i j := by simpa using congrArg f (h.left i j)
  right i j := by simpa using congrArg f (h.right i j)
  unit i := by simpa [BialgebraTable.map] using congrArg f (h.unit i)
  mul i j l := by simpa [BialgebraTable.map] using congrArg f (h.mul i j l)
  counit i := by simpa [BialgebraTable.map] using congrArg f (h.counit i)
  comul i j l := by simpa [BialgebraTable.map] using congrArg f (h.comul i j l)

theorem IsIso.of_separating {P : Type*} (f : P → R →+* T)
    (sep : ∀ a b : R, (∀ p, f p a = f p b) → a = b)
    (h : ∀ p, IsIso (x.map (f p)) (y.map (f p))
      (fun i j => f p (u i j)) (fun i j => f p (v i j))) : IsIso x y u v where
  left i j := by apply sep; intro p; simpa using (h p).left i j
  right i j := by apply sep; intro p; simpa using (h p).right i j
  unit i := by apply sep; intro p; simpa [BialgebraTable.map] using (h p).unit i
  mul i j l := by apply sep; intro p; simpa [BialgebraTable.map] using (h p).mul i j l
  counit i := by apply sep; intro p; simpa [BialgebraTable.map] using (h p).counit i
  comul i j l := by apply sep; intro p; simpa [BialgebraTable.map] using (h p).comul i j l

/-- The two tables describe isomorphic bialgebras in coordinates. -/
def Equivalent (x y : BialgebraTable ι R) : Prop := ∃ u v, IsIso x y u v

theorem Equivalent.map (h : Equivalent x y) (f : R →+* T) :
    Equivalent (x.map f) (y.map f) := by
  obtain ⟨u, v, h⟩ := h
  exact ⟨_, _, h.map f⟩

/-- If two bialgebra tables over R are isomorphic in a jointly faithful
family of field specializations, then they are isomorphic over any
algebraically closed field containing R. -/
theorem equivalent_of_dense {k P : Type*} [Field k] [IsAlgClosed k]
    (i : R →+* k) (hi : Function.Injective i) (f : P → R →+* k)
    (sep : ∀ a : R, (∀ p, f p a = 0) → a = 0)
    (h : ∀ p, Equivalent (x.map (f p)) (y.map (f p))) :
    Equivalent (x.map i) (y.map i) := by
  classical
  choose u v huv using h
  let U (i j : ι) (p : P) := u p i j
  let V (i j : ι) (p : P) := v p i j
  let := (RingHom.pi f).toAlgebra
  let data : Bool × ι × ι → P → k :=
    fun (b, i, j) => if b then U i j else V i j
  let T := Algebra.adjoin R (Set.range data)
  have : Algebra.FiniteType R T := Algebra.FiniteType.adjoin_of_finite (Set.finite_range data)
  let u' (i j : ι) : T := ⟨U i j, Algebra.subset_adjoin ⟨(true,i,j), rfl⟩⟩
  let v' (i j : ι) : T := ⟨V i j, Algebra.subset_adjoin ⟨(false,i,j), rfl⟩⟩
  let ev (p : P) : T →+* k := (Pi.evalRingHom _ p).comp T.val.toRingHom
  have hin : Function.Injective (algebraMap R T) := by
    intro a b e
    apply sub_eq_zero.mp
    apply sep
    intro p
    rw [map_sub, sub_eq_zero]
    exact congrArg (ev p) e
  have he : IsIso (x.map (algebraMap R T)) (y.map (algebraMap R T)) u' v' :=
    IsIso.of_separating ev (fun _ _ h => Subtype.ext (funext h)) huv
  let := i.toAlgebra
  obtain ⟨q⟩ := Affine.exists_generic_point (k := k) hi hin
  have hq := he.map q.toRingHom
  have hqi : q.toRingHom.comp (algebraMap R T) = i := RingHom.ext q.commutes
  rw [map_map, map_map, hqi] at hq
  exact ⟨_, _, hq⟩

end BialgebraTable
end CatLib.ScalarDescent
