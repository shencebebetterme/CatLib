/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:19:05 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Basic

/-! # Composing horizontal edges and crossing two successive edges

An indexing of pairs of edges gives a splitting of the composite
translation. A crossing of two consecutive horizontal edges has a
product of elementary entries at each pair of intermediate labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {𝕜 : Type*} [Field 𝕜] {I C : Type*} [Fintype I]
    [Category* C] [Preadditive C] [Linear 𝕜 C]
    {V : I → C} {X Y G : C ⥤ C} {d e f : I → I → ℕ} {R : I → I → Prop}

abbrev Pair (d e : I → I → ℕ) (x y : I) :=
  Σ j, Fin (d x j) × Fin (e j y)

abbrev Index (d e f : I → I → ℕ) := ∀ x y, Pair d e x y ≃ Fin (f x y)

namespace Horizontal
variable (h : Horizontal V X d) (l : Horizontal V Y e)

/-- Inclusion along a two-step path. -/
def joinIn (x y : I) (p : Pair d e x y) : V y ⟶ Y.obj (X.obj (V x)) :=
  l.into p.1 y p.2.2 ≫ Y.map (h.into x p.1 p.2.1)

/-- Projection along a two-step path. -/
def joinOut (x y : I) (p : Pair d e x y) : Y.obj (X.obj (V x)) ⟶ V y :=
  Y.map (h.out x p.1 p.2.1) ≫ l.out p.1 y p.2.2

variable [Y.Additive] (s : Basis 𝕜 V)

include s in
theorem join_dual (x y : I) (p q : Pair d e x y) :
    h.joinIn l x y p ≫ h.joinOut l x y q = if p = q then 𝟙 _ else 0 := by
  obtain ⟨j,a,b⟩ := p
  obtain ⟨k,c,d'⟩ := q
  simp only [joinIn,joinOut,Category.assoc]
  rw [← Category.assoc (Y.map _),← Y.map_comp]
  by_cases z : j = k
  · subst k
    rw [h.dual]
    by_cases u : a = c
    · subst c
      simp [l.dual]
    simp [u]
  rw [s.orthogonal z (h.into x j a ≫ h.out x k c)]
  simp [z]

theorem join_resolve (x : I) :
    ∑ y, ∑ p, h.joinOut l x y p ≫ h.joinIn l x y p = 𝟙 _ := by
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,joinOut,joinIn,Category.assoc]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, ∑ a, Y.map (h.out x j a ≫ h.into x j a) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [← Category.assoc,← Preadditive.sum_comp]
      simp only [Category.assoc,← Preadditive.comp_sum,l.resolve,Category.id_comp,Y.map_comp]
    _ = _ := by rw [← Y.map_id,← h.resolve]; simp only [Y.map_sum]

/-- Horizontal splitting in the prescribed indexing of pairs. -/
def comp (s : Basis 𝕜 V) (index : Index d e f) : Horizontal V (X ⋙ Y) f where
  into x y a := h.joinIn l x y ((index x y).symm a)
  out x y a := h.joinOut l x y ((index x y).symm a)
  dual x y a b := by rw [h.join_dual l s];simp
  resolve x := by
    refine Eq.trans ?_ (h.join_resolve l x)
    exact Finset.sum_congr rfl fun y _ => (index x y).symm.sum_comp
      (fun p => h.joinOut l x y p ≫ h.joinIn l x y p)

variable (index : Index d e f)

theorem comp_into (x y j : I) (a : Fin (d x j)) (b : Fin (e j y)) :
    (h.comp l s index).into x y (index x y ⟨j,a,b⟩) =
      l.into j y b ≫ Y.map (h.into x j a) := by
  exact congrArg (h.joinIn l x y) ((index x y).symm_apply_apply _)

theorem comp_out (x y j : I) (a : Fin (d x j)) (b : Fin (e j y)) :
    (h.comp l s index).out x y (index x y ⟨j,a,b⟩) =
      Y.map (h.out x j a) ≫ l.out j y b := by
  exact congrArg (h.joinOut l x y) ((index x y).symm_apply_apply _)

end Horizontal

/-- First slide through the inner edge, then through the outer edge. -/
def joinIso (χ : G ⋙ X ≅ X ⋙ G) (ψ : G ⋙ Y ≅ Y ⋙ G) : G ⋙ X ⋙ Y ≅ (X ⋙ Y) ⋙ G :=
  (Functor.associator G X Y).symm ≪≫ Functor.isoWhiskerRight χ Y ≪≫
    Functor.associator X G Y ≪≫ Functor.isoWhiskerLeft X ψ ≪≫ (Functor.associator X Y G).symm

variable {h : Horizontal V X d} {l : Horizontal V Y e} {g : Vertical V G R}
    {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G}

omit [Preadditive C] in
@[reassoc]
theorem joinIso_hom (A : C) :
    (joinIso χ ψ).hom.app A = Y.map (χ.hom.app A) ≫ ψ.hom.app (X.obj A) := by
  simp [joinIso]

omit [Preadditive C] in
@[reassoc]
theorem joinIso_inv (A : C) :
    (joinIso χ ψ).inv.app A = ψ.inv.app (X.obj A) ≫ Y.map (χ.inv.app A) := by
  simp [joinIso]

namespace Crossing
variable (a : Crossing 𝕜 h g χ) (b : Crossing 𝕜 l g ψ) [Y.Additive] [Y.Linear 𝕜]

theorem double_direct (x j y z : I) (t : Fin (d x j)) (w : Fin (e j y)) :
    (joinIso χ ψ).hom.app (V x) ≫ G.map (Y.map (h.out x j t) ≫ l.out j y w) ≫ g.out y z =
      ∑ v, ∑ k, ∑ p, ∑ q, (a.D x j v k t p * b.D j y k z w q) •
        (Y.map (X.map (g.out x v)) ≫ Y.map (h.out v k p) ≫ l.out k z q) := by
  have n : ψ.hom.app (X.obj (V x)) ≫ G.map (Y.map (h.out x j t)) =
      Y.map (G.map (h.out x j t)) ≫ ψ.hom.app (V j) := (ψ.hom.naturality _).symm
  rw [joinIso_hom,G.map_comp,Category.assoc,Category.assoc,
    ← Category.assoc (ψ.hom.app _),n,Category.assoc,b.direct]
  simp only [Preadditive.comp_sum,Linear.comp_smul]
  have u (k : I) :
      Y.map (χ.hom.app (V x)) ≫ Y.map (G.map (h.out x j t)) ≫ Y.map (g.out j k) =
      ∑ v, ∑ p, a.D x j v k t p • (Y.map (X.map (g.out x v)) ≫ Y.map (h.out v k p)) := by
    rw [← Y.map_comp (G.map (h.out x j t)),← Y.map_comp]
    simp only [a.direct,Y.map_sum,Y.map_smul,Y.map_comp]
  rw [Finset.sum_comm (f := fun v k => ∑ p, ∑ q, _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [← Category.assoc]
  simp_rw [Category.assoc (Y.map (χ.hom.app (V x))) _ (Y.map (g.out j k)),u]
  simp only [Preadditive.sum_comp,Linear.smul_comp,Finset.smul_sum,smul_smul,Category.assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => by
    rw [Finset.sum_comm]
    simp [mul_comm]

theorem double_inverse (x v k z : I) (p : Fin (d v k)) (q : Fin (e k z)) :
    (joinIso χ ψ).inv.app (V x) ≫ Y.map (X.map (g.out x v)) ≫ Y.map (h.out v k p) ≫ l.out k z q =
      ∑ y, ∑ j, ∑ t, ∑ w, (a.E x j v k p t * b.E j y k z q w) •
        (G.map (Y.map (h.out x j t) ≫ l.out j y w) ≫ g.out y z) := by
  have n (j : I) (t : Fin (d x j)) :
      ψ.inv.app (X.obj (V x)) ≫ Y.map (G.map (h.out x j t)) =
        G.map (Y.map (h.out x j t)) ≫ ψ.inv.app (V j) := (ψ.inv.naturality _).symm
  rw [joinIso_inv,Category.assoc,← Category.assoc (Y.map (X.map _)),
    ← Category.assoc (Y.map (χ.inv.app _)),← Y.map_comp (X.map _),
    ← Y.map_comp,a.inverse]
  simp only [Y.map_sum,Y.map_smul,Preadditive.sum_comp,Preadditive.comp_sum,
    Linear.smul_comp,Linear.comp_smul,Y.map_comp,Category.assoc]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Category.assoc (ψ.inv.app _),n,Category.assoc,b.inverse]
  simp only [Preadditive.comp_sum,Linear.comp_smul,Finset.smul_sum,smul_smul,
    G.map_comp,Category.assoc]

variable (s : Basis 𝕜 V) (index : Index d e f)

def joinD (x y v z : I) (p : Pair d e x y) (q : Pair d e v z) : 𝕜 :=
  a.D x p.1 v q.1 p.2.1 q.2.1 * b.D p.1 y q.1 z p.2.2 q.2.2

def joinE (x y v z : I) (p : Pair d e x y) (q : Pair d e v z) : 𝕜 :=
  a.E x p.1 v q.1 q.2.1 p.2.1 * b.E p.1 y q.1 z q.2.2 p.2.2

omit [Fintype I] in
theorem unindex (x y : I) (p : Pair d e x y) :
    (index x y).symm (index x y p) = p := (index x y).symm_apply_apply p

/-- Composition with the given enumeration of two-step paths. -/
def comp : Crossing 𝕜 (h.comp l s index) g (joinIso χ ψ) where
  D x y v z u w := a.joinD b x y v z ((index x y).symm u) ((index v z).symm w)
  E x y v z w u := a.joinE b x y v z ((index x y).symm u) ((index v z).symm w)
  d_zero x y v z ne u w := by
    unfold joinD
    by_cases r : R x v
    · rw [b.d_zero _ _ _ _ (fun t => ne ⟨r,t.2⟩),mul_zero]
    rw [a.d_zero _ _ _ _ (fun t => r t.1),zero_mul]
  e_zero x y v z ne w u := by
    unfold joinE
    by_cases r : R x v
    · rw [b.e_zero _ _ _ _ (fun t => ne ⟨r,t.2⟩),mul_zero]
    rw [a.e_zero _ _ _ _ (fun t => r t.1),zero_mul]
  direct x y z u := by
    obtain ⟨⟨j,t,w⟩,rfl⟩ := (index x y).surjective u
    rw [Horizontal.comp_out,a.double_direct b]
    refine Finset.sum_congr rfl fun v _ => ?_
    conv_rhs => rw [← (index v z).sum_comp]
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Horizontal.comp_out,
      unindex,Functor.comp_map]
    rfl
  inverse x v z w := by
    obtain ⟨⟨k,p,q⟩,rfl⟩ := (index v z).surjective w
    rw [Horizontal.comp_out]
    change (joinIso χ ψ).inv.app (V x) ≫ Y.map (X.map (g.out x v)) ≫
      Y.map (h.out v k p) ≫ l.out k z q = _
    rw [a.double_inverse b]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_rhs => rw [← (index x y).sum_comp]
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Horizontal.comp_out,
      unindex]
    rfl

theorem comp_D (x y v z j k : I) (t : Fin (d x j)) (w : Fin (e j y))
    (p : Fin (d v k)) (q : Fin (e k z)) :
    (a.comp b s index).D x y v z (index x y ⟨j,t,w⟩) (index v z ⟨k,p,q⟩) =
      a.D x j v k t p * b.D j y k z w q := by
  simp only [comp,unindex]
  rfl

theorem comp_E (x y v z j k : I) (t : Fin (d x j)) (w : Fin (e j y))
    (p : Fin (d v k)) (q : Fin (e k z)) :
    (a.comp b s index).E x y v z (index v z ⟨k,p,q⟩) (index x y ⟨j,t,w⟩) =
      a.E x j v k p t * b.E j y k z q w := by
  simp only [comp,unindex]
  rfl

end Crossing
end CatLib.Connection
