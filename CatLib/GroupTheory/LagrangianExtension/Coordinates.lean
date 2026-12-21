/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:49:07 +08:00
-/
module

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.Category.Grp.Basic

/-! # Cyclic coordinates for additive functors on finite abelian groups -/
@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
universe u v w
variable {A B C : Type u} [CommGroup A] [CommGroup B] [CommGroup C]
  [Finite A] [Finite B] [Finite C]

/-- Contravariant, with multiplicative notation for both group laws. -/
structure AdditiveInvariant where
  obj (G : Type u) [CommGroup G] [Finite G] : CommGrpCat.{v}
  map {G H : Type u} [CommGroup G] [CommGroup H] [Finite G] [Finite H] :
    (G →* H) →* (obj H →* obj G)
  id {G : Type u} [CommGroup G] [Finite G] : map (MonoidHom.id G) = MonoidHom.id (obj G)
  comp {G H K : Type u} [CommGroup G] [CommGroup H] [CommGroup K]
    [Finite G] [Finite H] [Finite K] (g : H →* K) (f : G →* H) (x : obj K) :
    map (g.comp f) x = map f (map g x)

namespace AdditiveInvariant

structure Axes (B : Type u) [CommGroup B] where
  ι : Type
  [finite : Fintype ι]
  V : ι → Type u
  [group : ∀ i, CommGroup (V i)]
  [small : ∀ i, Finite (V i)]
  [cyclic : ∀ i, IsCyclic (V i)]
  inc (i : ι) : V i →* B
  pr (i : ι) : B →* V i
  same (i : ι) : (pr i).comp (inc i) = MonoidHom.id _
  diff (i j : ι) : i ≠ j → (pr i).comp (inc j) = 1
  total : ∏ i, (inc i).comp (pr i) = MonoidHom.id B

attribute [instance] Axes.finite Axes.group Axes.small Axes.cyclic

def axes (B : Type u) [CommGroup B] [Finite B] : Axes B := Classical.choice (by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite B
  let V i := Multiplicative (ZMod (n i))
  let W i := ULift.{u} (V i)
  let l (i : ι) : W i ≃* V i := MulEquiv.ulift
  let inc (i : ι) := (e.symm.toMonoidHom.comp (MonoidHom.mulSingle V i)).comp
    (l i).toMonoidHom
  let pr (i : ι) := (l i).symm.toMonoidHom.comp ((Pi.evalMonoidHom V i).comp e.toMonoidHom)
  have : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  have : ∀ i, IsCyclic (W i) :=
    fun i => isCyclic_of_injective (l i).toMonoidHom (l i).injective
  refine ⟨⟨ι,W,inc,pr,?_,?_,?_⟩⟩
  · intro i
    exact MonoidHom.ext fun x => by simp [pr,inc]
  · intro i j h
    exact MonoidHom.ext fun x => by simp [pr,inc,Pi.mulSingle_eq_of_ne h]
  · apply MonoidHom.ext
    intro x
    apply e.injective
    ext i
    simp [inc,pr,MonoidHom.finsetProd_apply,← map_prod,Finset.prod_apply])

variable (F : AdditiveInvariant.{u,v}) (a : Axes B)

def decompose : F.obj B ≃* ∀ i, F.obj (a.V i) where
  toFun x i := F.map (a.inc i) x
  invFun y := ∏ i, F.map (a.pr i) (y i)
  left_inv x := by
    simp only [← F.comp,← MonoidHom.finsetProd_apply,← map_prod,a.total,F.id,
      MonoidHom.id_apply]
  right_inv y := by
    funext j
    dsimp only
    rw [map_prod,Finset.prod_eq_single j]
    · rw [← F.comp,a.same,F.id,MonoidHom.id_apply]
    · intro i _ h
      rw [← F.comp,a.diff i j h,map_one,MonoidHom.one_apply]
    · simp
  map_mul' x y := funext fun i => map_mul _ _ _

theorem matrix (b : Axes A) (f : A →* B) (x : F.obj B) (j : b.ι) :
    F.decompose b (F.map f x) j =
      ∏ i, F.map ((a.pr i).comp (f.comp (b.inc j))) (F.decompose a x i) := by
  have e : F.map (f.comp (b.inc j)) x =
      F.map (f.comp (b.inc j)) ((F.decompose a).symm (F.decompose a x)) := by
    rw [MulEquiv.symm_apply_apply]
  rw [F.comp] at e
  refine e.trans ?_
  change F.map (f.comp (b.inc j)) (∏ i, F.map (a.pr i) (F.decompose a x i)) = _
  rw [map_prod]
  simp only [F.comp]

variable (G : AdditiveInvariant.{u,w})
  (e : ∀ (B : Type u) [CommGroup B] [Finite B] [IsCyclic B], F.obj B ≃* G.obj B)

/-- Any comparison on finite cyclic groups extends to a pointwise isomorphism. -/
def compare (B : Type u) [CommGroup B] [Finite B] : F.obj B ≃* G.obj B :=
  ((F.decompose (axes B)).trans (MulEquiv.piCongrRight (fun i => e ((axes B).V i)))).trans
    (G.decompose (axes B)).symm

theorem compare_apply (x : F.obj B) (i : (axes B).ι) :
    G.decompose (axes B) (compare F G e B x) i =
      e ((axes B).V i) (F.decompose (axes B) x i) := by
  simp only [compare,MulEquiv.trans_apply,MulEquiv.apply_symm_apply]
  rfl

/-- Naturality follows from the squares on all maps between finite cyclic groups. -/
theorem compare_natural
    (h : ∀ {A B : Type u} [CommGroup A] [CommGroup B] [Finite A] [Finite B] [IsCyclic A]
      [IsCyclic B] (f : A →* B) (x : F.obj B), e A (F.map f x) = G.map f (e B x))
    (f : A →* B) (x : F.obj B) :
    compare F G e A (F.map f x) = G.map f (compare F G e B x) := by
  apply (G.decompose (axes A)).injective
  funext j
  rw [compare_apply,F.matrix (axes B),G.matrix (axes B),map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [h,compare_apply]

end AdditiveInvariant
end CatLib
