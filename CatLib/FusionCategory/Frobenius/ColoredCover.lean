/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:35:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalCover

/-! # Monodromy with labels forgotten within each color -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

variable {n m : ℕ} {B R G : Type} [CommRing B] [CommRing R] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {D S : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {Q : Subgroup (RingAut S)}
    {P : Realized m e v ρ D S}

/-- A group on the total space inducing precisely the prescribed group
of coordinate permutations. The kernel is the ordered deck group. -/
structure Labels (P : Realized m e v ρ D S) (H : Subgroup (Equiv.Perm (Fin n)))
    (Q : Subgroup (RingAut S)) : Prop where
  scalar : let _ := scalarTower P.params P.layer.le; Point.Preserves B Q
  acts : ∀ g : Q, ∃ s : H, ∀ i, g.val (P.var i) = P.var (s.val i)
  all : ∀ s : H, ∃ g : Q, ∀ i, g.val (P.var i) = P.var (s.val i)
  contains : P.layer.group ≤ Q
  fixed : ∀ g : Q, (∀ i, g.val (P.var i) = P.var i) → g.val ∈ P.layer.group

variable {X : Type} [TopologicalSpace X]

structure Marking (H : Subgroup (Equiv.Perm (Fin n))) (q : Space n → X) : Prop where
  loc : IsLocalHomeomorph q
  onto : Surjective q
  fiber : ∀ u v, q u = q v ↔ ∃ s : H, ∀ i, v.val (s.val i) = u.val i

namespace Labels

variable (A : Labels P H Q)

include A

theorem free (pos : 0 < m) :
    let _ := scalarTower P.params P.layer.le
    ∀ (g : Q) (x : Point B S), (∀ a, x.hom (g.val a) = x.hom a) → g = 1 := by
  intro _ g x fix
  obtain ⟨s,h⟩ := A.acts g
  have e (i) : s.val i = i := (P.project x).2.1
    ((congrArg x.hom (h i)).symm.trans (fix _))
  have u := A.fixed g (fun i => by rw [h,e])
  exact Subtype.ext (congrArg (fun g : P.layer.group => g.val) (P.layer.free_point pos ⟨_,u⟩ x fix))

variable {q : Space n → X} (M : Marking H q)
include M

theorem orbit :
    let _ := scalarTower P.params P.layer.le
    ∀ x y : Point B S, q (P.project x) = q (P.project y) ↔
      ∃ g : Q, ∀ a, y.hom (g.val a) = x.hom a := by
  intro _ x y
  rw [M.fiber]
  constructor
  · rintro ⟨s,t⟩
    obtain ⟨g,h⟩ := A.all s
    let z := Point.mk (y.hom.comp (A.scalar.automorphism g))
    have e : P.project x = P.project z := Subtype.ext (funext fun i =>
      ((congrArg y.hom (h i)).trans (t i)).symm)
    obtain ⟨u,eq⟩ := (P.orbit x z).mp e
    exact ⟨g * (⟨u.val,A.contains u.2⟩ : Q),fun a => eq a⟩
  rintro ⟨g,t⟩
  obtain ⟨s,h⟩ := A.acts g
  exact ⟨s,fun i => (congrArg y.hom (h i)).symm.trans (t _)⟩

variable [IsDomain R]

theorem regular (pos : 0 < m) :
    let _ := scalarTower P.params P.layer.le
    let _ := A.scalar.action
    IsQuotientCoveringMap (q ∘ P.project) Q := by
  let _ := scalarTower P.params P.layer.le
  exact A.scalar.regular (M.loc.comp P.local_projection) (M.onto.comp P.onto)
    (A.orbit M) (A.free pos)

theorem monodromy (pos : 0 < m) (x : X) :
    let _ := scalarTower P.params P.layer.le
    ∃ (φ : Point B S) (act : (FundamentalGroup X x)ᵐᵒᵖ →* Q),
      Point.Monodromy (q ∘ P.project) φ act := by
  let _ := scalarTower P.params P.layer.le
  have := P.paths
  obtain ⟨φ,t⟩ := (M.onto.comp P.onto) x
  exact ⟨φ,A.scalar.monodromy (A.regular M pos) φ t⟩

end Labels
end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
