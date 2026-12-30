/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:46:51 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.PostcompositionFrame

/-! # Interchange of left and right decompositions

Left composition and right composition commute on an endofunctor
category. In transition frames this gives change-of-basis matrices.
Their product and naturality identities keep all slot indices, including
multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Transition
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {I S T U k : Type*} [Field k] [DecidableEq I]
    {a : Transition I S} {b : Transition I T} {c : Transition I U}
    {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {N : I → C ⥤ C} {F G H : C ⥤ C}

/-- The regular left action by precomposition. -/
abbrev pre (H : C ⥤ C) := (Functor.whiskeringLeft C C C).obj H

theorem pre_linear (H : C ⥤ C) : (pre H).Linear k where
  map_smul _ _ := rfl

attribute [local instance] post_linear pre_linear

abbrev Crossing (k I S U : Type*) := Entries k I (S × U) (U × S)

def Crossing.mul [Fintype U] (a : Transition I S)
    (x : Crossing k I S U) (y : Crossing k I T U) : Crossing k I (S × T) U :=
  fun i p q => ∑ u, y (a.target i p.1.1) (p.1.2,p.2) (u,q.2.2) * x i (p.1.1,u) (q.1,q.2.1)

namespace Frame

variable (P : Frame N (post F) a) (Q : Frame N (post G) b) (R : Frame N (pre H) c)
    [F.Additive] [G.Additive]

abbrev join : Frame N (post (F ⋙ G)) (a.mul b) := P.mul Q

def Exchanges [Fintype S] [Fintype U] (x : Crossing k I S U) : Prop :=
  (P.mul R).Represents (R.mul P) (𝟙 _) x

variable {P Q R} [Fintype S] [Fintype T] [Fintype U]
    {x : Crossing k I S U} {y : Crossing k I T U}

theorem Exchanges.naturality [DecidableEq U] {f : F ⟶ G} {m : Entries k I S T}
    (p : P.Exchanges R x) (q : Q.Exchanges R y)
    (h : P.Represents Q (lift f) m) (z : ∀ i, 𝟙 (N i) ≠ 0)
    (i : I) (s : S) (t r : U) (w : T) (v : (c.mul b).valid i (r,w) = true) :
    (∑ j, (if a.target i s = b.target i j then m i s j else 0) * y i (j,t) (r,w)) =
      ∑ j, x i (s,t) (r,j) * m (c.target i r) j w := by
  unfold Exchanges at p q
  have d := ((h.right R).comp q).compare (p.comp (h.left R)) (by rw [comp_id,id_comp]; rfl)
    z i (s,t) (r,w) v
  simpa [Entries.comp,Entries.left,Entries.right,Fintype.sum_prod_type,
    ite_mul,mul_ite,ite_and] using d

/-- Concatenation of right actions. The intermediate left slot is the
only index which has to be summed over. -/
theorem Exchanges.mul [DecidableEq S] [DecidableEq T] [G.Linear k]
    (p : P.Exchanges R x) (q : Q.Exchanges R y)
    (hx : ∀ i s t, x i s t ≠ 0 → (a.mul c).target i s = (c.mul a).target i t) :
    (P.join Q).Exchanges R (Crossing.mul a x y) := by
  unfold Exchanges at *
  let m : Entries k I ((S × T) × U) ((S × U) × T) :=
    fun i p q => Entries.left a y i (p.1.1,p.1.2,p.2) (q.1.1,q.1.2,q.2)
  have g : ((P.mul Q).mul R).Represents ((P.mul R).mul Q) (𝟙 _) m := by
    have h := q.left P
    exact h.changeSlots (A := (P.mul Q).mul R) (B := (P.mul R).mul Q)
      (Equiv.prodAssoc S T U) (Equiv.prodAssoc S U T)
      (fun i j p => inclusion_assoc P Q R i j _ _ _)
      (fun i j p => inclusion_assoc P R Q i j _ _ _)
  let n : Entries k I ((S × U) × T) (U × S × T) :=
    fun i p q => if p.2 = q.2.2 then x i p.1 (q.1,q.2.1) else 0
  have f : ((P.mul R).mul Q).Represents (R.mul (P.mul Q)) (𝟙 _) n := by
    have h := p.right Q
    have eq : Functor.whiskerRight (𝟙 (post F ⋙ pre H)) (post G) = 𝟙 _ := by
      ext
      simp
    rw [eq] at h
    have e := h.changeSlots (A := (P.mul R).mul Q) (B := R.mul (P.mul Q))
      id (Equiv.prodAssoc U S T).symm (fun _ _ _ => rfl)
      (fun i j p => (inclusion_assoc R P Q i j _ _ _).symm)
    convert e using 1
    funext i p q
    simp only [n,Entries.right,id_eq,Equiv.prodAssoc_symm_apply]
    by_cases h : x i p.1 (q.1,q.2.1) = 0
    · simp [h]
    simp [hx _ _ _ h]
  have d := g.comp f
  rw [comp_id] at d
  rw [show Crossing.mul a x y = Entries.comp m n from ?_]
  · exact d
  funext i p q
  simp [Entries.comp,m,n,Fintype.sum_prod_type,Entries.left,Crossing.mul,ite_mul,mul_ite]

end Frame
end CatLib.Transition
