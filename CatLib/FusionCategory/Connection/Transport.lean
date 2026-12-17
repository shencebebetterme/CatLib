/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:22:21 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Composition

/-! # Transport of a trivalent vertex and a cap along a vertical edge

The entries of a morphism from the double horizontal translation are
read by composing with the corresponding path inclusions. Sliding the
vertical edge through the two inputs contributes two direct crossings.
A trivalent vertex has an additional inverse crossing at its output.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable (𝕜 : Type*) {I : Type*}

/-- Coefficients of a trivalent vertex at `x`. The output index comes first. -/
abbrev Tri (d : I → I → ℕ) (x : I) :=
  ∀ y j, Fin (d x y) → Fin (d x j) → Fin (d j y) → 𝕜

/-- Coefficients of a cap at `x`. -/
abbrev Cap (d : I → I → ℕ) (x : I) :=
  ∀ j, Fin (d x j) → Fin (d j x) → 𝕜

variable {𝕜} [Field 𝕜] [Fintype I] {d : I → I → ℕ}

/-- Pass the input pair through `D` and the output through `E`. -/
def stepTri (D : Direct 𝕜 d) (E : Inverse 𝕜 d) (x v : I) (T : Tri 𝕜 d x) : Tri 𝕜 d v :=
  fun z k a b c =>
    ∑ y, ∑ j, ∑ w, D j y k z w c * ∑ t, D x j v k t b * ∑ u, E x y v z a u * T y j u t w

/-- A cap has no horizontal output edge. -/
def stepCap (D : Direct 𝕜 d) (x v : I) (K : Cap 𝕜 d x) : Cap 𝕜 d v :=
  fun k b c => ∑ j, ∑ w, D j x k v w c * ∑ t, D x j v k t b * K j t w

variable {C : Type*} [Category* C] [Preadditive C] [Linear 𝕜 C]
    {V : I → C} {X G : C ⥤ C} {R : I → I → Prop}
    {χ : G ⋙ X ≅ X ⋙ G}

omit [Preadditive C] in
/-- A trivalent vertex commutes with the vertical translation. -/
def FlatTri (χ : G ⋙ X ≅ X ⋙ G) (m : X ⋙ X ⟶ X) : Prop :=
  ∀ A, m.app (G.obj A) ≫ χ.hom.app A =
    (joinIso χ χ).hom.app A ≫ G.map (m.app A)

omit [Preadditive C] in
/-- A cap commutes with the vertical translation. -/
def FlatCap (χ : G ⋙ X ≅ X ⋙ G) (p : X ⋙ X ⟶ 𝟭 C) : Prop :=
  ∀ A, p.app (G.obj A) = (joinIso χ χ).hom.app A ≫ G.map (p.app A)

namespace Horizontal
variable (h : Horizontal V X d) (s : Basis 𝕜 V)

/-- Read one coefficient of an arrow out of a double translation. -/
def coeff (x y : I) (f : X.obj (X.obj (V x)) ⟶ V y) (j : I)
    (t : Fin (d x j)) (w : Fin (d j y)) : 𝕜 :=
  (s.scale y).symm (h.joinIn h x y ⟨j,t,w⟩ ≫ f)

def tri (m : X ⋙ X ⟶ X) (x : I) : Tri 𝕜 d x :=
  fun y j u t w => h.coeff s x y (m.app (V x) ≫ h.out x y u) j t w

def cap (p : X ⋙ X ⟶ 𝟭 C) (x : I) : Cap 𝕜 d x :=
  fun j t w => h.coeff s x x (p.app (V x)) j t w

variable [X.Additive]

theorem expand (x y : I) (f : X.obj (X.obj (V x)) ⟶ V y) :
    f = ∑ j, ∑ t, ∑ w, h.coeff s x y f j t w • (X.map (h.out x j t) ≫ h.out j y w) := by
  conv_lhs => rw [← Category.id_comp f,← h.join_resolve h x,Preadditive.sum_comp]
  rw [Finset.sum_eq_single y]
  · simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun w _ => ?_
    rw [Category.assoc,← s.recover y (h.joinIn h x y ⟨j,t,w⟩ ≫ f),
      Linear.comp_smul,Category.comp_id]
    rfl
  · intro z _ ne
    rw [Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Category.assoc,s.orthogonal ne (h.joinIn h x z p ≫ f),comp_zero]
  simp

end Horizontal
namespace Crossing
variable {h : Horizontal V X d} {g : Vertical V G R} (a : Crossing 𝕜 h g χ)
    (s : Basis 𝕜 V) (x v : I) (edge : R x v)

private def read (h : Horizontal V X d) (g : Vertical V G R) (s : Basis 𝕜 V)
    (x v z : I) (p : Pair d d v z) :
    (X.obj (X.obj (G.obj (V x))) ⟶ V z) →ₗ[𝕜] 𝕜 :=
  (s.scale z).symm.toLinearMap.comp
    (Linear.leftComp 𝕜 _ (h.joinIn h v z p ≫ X.map (X.map (g.into x v))))

include edge in
private theorem read_path (h : Horizontal V X d) (g : Vertical V G R) (z : I) (p : Pair d d v z)
    (f : X.obj (X.obj (V v)) ⟶ V z) :
    read h g s x v z p (X.map (X.map (g.out x v)) ≫ f) =
      (s.scale z).symm (h.joinIn h v z p ≫ f) := by
  change (s.scale z).symm ((_ ≫ _) ≫ _ ≫ _) = _
  rw [Category.assoc,← Category.assoc (X.map _),← X.map_comp,← X.map_comp,
    g.dual _ _ edge,X.map_id,X.map_id,Category.id_comp]

variable [X.Additive]
include edge in
private theorem read_sum (h : Horizontal V X d) (g : Vertical V G R) (z : I) (p : Pair d d v z)
    (f : ∀ u, Pair d d u z → 𝕜) :
    read h g s x v z p (∑ u, ∑ q, f u q •
      (X.map (X.map (g.out x u)) ≫ h.joinOut h u z q)) = f v p := by
  simp only [map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_eq_single v]
  · rw [Finset.sum_eq_single p]
    · rw [read_path s x v edge,Horizontal.join_dual _ _ s,ite_eq_left rfl,
        ← (s.scale_apply z 1).trans (one_smul 𝕜 _),LinearEquiv.symm_apply_apply,mul_one]
    · intro q _ ne
      rw [read_path s x v edge,Horizontal.join_dual _ _ s,ite_eq_right ne.symm,map_zero,mul_zero]
    simp
  · intro u _ ne
    refine Finset.sum_eq_zero fun q _ => ?_
    change f u q * (s.scale z).symm ((_ ≫ _) ≫ _ ≫ _) = 0
    rw [Category.assoc,← Category.assoc (X.map _),← X.map_comp,← X.map_comp,
      s.orthogonal ne.symm (g.into x v ≫ g.out x u),X.map_zero,X.map_zero,
      zero_comp,comp_zero,map_zero,mul_zero]
  simp

variable [X.Linear 𝕜]

include edge in
private theorem read_double (j y z : I) (p : Pair d d v z)
    (t : Fin (d x j)) (w : Fin (d j y)) :
    read h g s x v z p ((joinIso χ χ).hom.app (V x) ≫
      G.map (X.map (h.out x j t) ≫ h.out j y w) ≫ g.out y z) =
      a.D x j v p.1 t p.2.1 * a.D j y p.1 z w p.2.2 := by
  rw [a.double_direct a]
  have r := read_sum s x v edge h g z p (fun u q =>
    a.D x j u q.1 t q.2.1 * a.D j y q.1 z w q.2.2)
  simpa only [Fintype.sum_sigma,Fintype.sum_prod_type,Horizontal.joinOut] using r

variable [G.Additive] [G.Linear 𝕜]

include edge a in
private theorem read_transport (y z : I) (p : Pair d d v z)
    (f : X.obj (X.obj (V x)) ⟶ V y) :
    read h g s x v z p ((joinIso χ χ).hom.app (V x) ≫ G.map f ≫ g.out y z) =
      ∑ j, ∑ t, ∑ w, h.coeff s x y f j t w *
        (a.D x j v p.1 t p.2.1 * a.D j y p.1 z w p.2.2) := by
  conv_lhs => rw [h.expand s x y f]
  simp only [G.map_sum,G.map_smul,Preadditive.sum_comp,Preadditive.comp_sum,
    Linear.smul_comp,Linear.comp_smul,map_sum,map_smul,smul_eq_mul]
  simp_rw [a.read_double s x v edge]

include edge a in
/-- The cap at the target of any vertical edge is determined by its
coefficients at the source and the two direct crossing matrices. -/
theorem transport_cap (p : X ⋙ X ⟶ 𝟭 C) (flat : FlatCap χ p) :
    h.cap s p v = stepCap a.D x v (h.cap s p x) := by
  funext k b c
  have q : X.map (X.map (g.out x v)) ≫ p.app (V v) =
      (joinIso χ χ).hom.app (V x) ≫ G.map (p.app (V x)) ≫ g.out x v := by
    have n : X.map (X.map (g.out x v)) ≫ p.app (V v) =
        p.app (G.obj (V x)) ≫ g.out x v := p.naturality _
    rw [n,flat,Category.assoc]
  have eq := a.read_transport s x v edge x v ⟨k,b,c⟩ (p.app (V x))
  rw [← q,read_path s x v edge] at eq
  refine eq.trans ?_
  unfold stepCap Horizontal.cap
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by dsimp only; ring

omit [X.Additive] [X.Linear 𝕜] [G.Additive] [G.Linear 𝕜] in
include a in
private theorem tri_slide (m : X ⋙ X ⟶ X) (flat : FlatTri χ m) (z : I) (u : Fin (d v z)) :
    X.map (X.map (g.out x v)) ≫ m.app (V v) ≫ h.out v z u =
      ∑ y, ∑ i, a.E x y v z u i •
        ((joinIso χ χ).hom.app (V x) ≫ G.map (m.app (V x) ≫ h.out x y i) ≫ g.out y z) := by
  have n : X.map (X.map (g.out x v)) ≫ m.app (V v) =
      m.app (G.obj (V x)) ≫ X.map (g.out x v) := m.naturality _
  have p : X.map (g.out x v) ≫ h.out v z u =
      χ.hom.app (V x) ≫ ∑ y, ∑ i, a.E x y v z u i •
        (G.map (h.out x y i) ≫ g.out y z) := by
    rw [← a.inverse,χ.hom_inv_id_app_assoc]
  rw [← Category.assoc,n,Category.assoc,p,← Category.assoc,flat,Category.assoc]
  simp only [Preadditive.comp_sum,Linear.comp_smul,G.map_comp,Category.assoc]

include edge a in
/-- Transport a trivalent vertex. For a fixed output label and path
the formula contracts two direct crossings and one inverse crossing. -/
theorem transport_tri (m : X ⋙ X ⟶ X) (flat : FlatTri χ m) :
    h.tri s m v = stepTri a.D a.E x v (h.tri s m x) := by
  funext z k u b c
  have eq := congrArg (read h g s x v z ⟨k,b,c⟩) (a.tri_slide x v m flat z u)
  rw [read_path s x v edge] at eq
  simp only [map_sum,map_smul,smul_eq_mul,a.read_transport s x v edge] at eq
  refine eq.trans ?_
  unfold stepTri Horizontal.tri
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring

end Crossing
end CatLib.Connection
