/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:03:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.RealizedLevels

/-! # Testing global inertia on marked layers
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CatLib.PlaneConfiguration ColoredBraid Sphere
variable {n : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] {x : Fin n → K}
    {ι : Type*} {w : Fin n → ι} {Q R : Type} [Group Q] [Group R]
    {π : group k x (colorPerm w) →* Q} {q : stabilizer w →* Q}
    {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0} {m : ℕ}
    {L : IntermediateField k K} {y : Form n → Kˣ}
    {A : Layer m (units h hn) y L (flags h hn)}
    {i : Choice (Form n)} {Z : Set (Form n)} {c : Form n → k} {d : Form n}
    {g a : Gal(K/(fieldOf k (units h hn)))}

def orderMap (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0)
    (H : Subgroup (Equiv.Perm (Fin n))) :
    Gal(K/(fieldOf k (units h hn))) →* group k x H where
  toFun g := ordered h hn g H
  map_one' := rfl
  map_mul' _ _ := rfl

omit [IsAlgClosed k] in
theorem Through.ordered_map (v : Through L π) :
    ∀ t : Gal(K/(fieldOf k (units h hn))), (∀ z ∈ L, t z = z) →
      (π.comp (orderMap h hn (colorPerm w))) t = 1 :=
  fun _ e => v _ e

omit [IsAlgClosed k] in
theorem lower_point (v : Above (⊤ : IntermediateField k K) i Z c g) :
    Above L i Z c g := by
  have sub : charts (weight (units h hn)) L i ≤
      charts (weight (units h hn)) (⊤ : IntermediateField k K) i :=
    fun _ t => ⟨trivial,t.2⟩
  obtain ⟨ψ,z,t⟩ := v
  exact ⟨ψ.comp (Subring.inclusion sub),
    ⟨z.nonzero,fun b _ eq => z.scalar b _ eq,fun s b hb _ eq => z.ratio s b hb _ eq⟩,
    fun _ _ eq => t _ _ eq⟩

variable [Algebra.IsAlgebraic (fieldOf k (units h hn)) K] [IsAlgClosed K]

theorem RealizedAt.cyclic (r : RealizedAt h hn π q) (z : Shape k Z c d) (pr : Priority Z i)
    (v : Above (⊤ : IntermediateField k K) i Z c g) :
    ∃ b ∈ twists (stabilizer w), ∃ a : ℕ, IsConj (q b ^ a) (π (ordered h hn g (colorPerm w))) := by
  obtain ⟨m,L,_,_,_,_,y,A,_,t,p⟩ := r
  obtain ⟨b,hb,u,e,prim,con⟩ := p.directions z i pr
  obtain ⟨x,a,eq⟩ := A.image_generated (t.ordered_map (h := h) (hn := hn))
    (z.crosses h hn) e (lower_point v) prim
  exact ⟨b,hb,a,(IsConj.pow a con.symm).trans (isConj_iff.mpr ⟨x,eq.symm⟩)⟩

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
