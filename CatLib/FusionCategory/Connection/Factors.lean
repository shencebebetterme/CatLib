/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:19:48 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Basic

/-! # Projecting horizontal edge spaces

A pair of rectangular matrices with product one selects a summand in
each horizontal multiplicity space. If the resulting projectors commute
with the direct crossing along a spanning tree, they are determined by
their value at the root. No flatness equations on the other edges are
needed to identify the matrices of an existing summand.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (𝕜 : Type*) [Field 𝕜] {L C : Type*} [Category* C] [Preadditive C] [Linear 𝕜 C]

/-- Choices of basis for an image, with inclusion `J` and projection `I`. -/
structure Factors (d m : L → L → ℕ) where
  I : ∀ x y, Matrix (Fin (m x y)) (Fin (d x y)) 𝕜
  J : ∀ x y, Matrix (Fin (d x y)) (Fin (m x y)) 𝕜
  split : ∀ x y, I x y * J x y = 1

namespace Factors

variable {𝕜} [Fintype L] {V : L → C} {X Y G : C ⥤ C} {d m : L → L → ℕ}
    {R : L → L → Prop} {χ : G ⋙ X ≅ X ⋙ G}
    (f : Factors 𝕜 d m) (h : Horizontal V X d) (s : Basis 𝕜 V)

def P (x y : L) := f.J x y * f.I x y

def into (x y : L) (a : Fin (m x y)) : V y ⟶ X.obj (V x) :=
  ∑ b, f.J x y b a • h.into x y b

def out (x y : L) (a : Fin (m x y)) : X.obj (V x) ⟶ V y :=
  ∑ b, f.I x y a b • h.out x y b

def projector (x : L) : X.obj (V x) ⟶ X.obj (V x) :=
  ∑ y, ∑ a, f.out h x y a ≫ f.into h x y a

theorem into_out (x y : L) (a : Fin (m x y)) (b : Fin (d x y)) :
    f.into h x y a ≫ h.out x y b = f.J x y b a • 𝟙 _ := by
  simp [into,Preadditive.sum_comp,Linear.smul_comp,h.dual,smul_ite]

theorem dual (x y : L) (a b : Fin (m x y)) :
    f.into h x y a ≫ f.out h x y b = if a = b then 𝟙 _ else 0 := by
  simp only [out,Preadditive.comp_sum,Linear.comp_smul,into_out,smul_smul,← Finset.sum_smul]
  rw [← Matrix.mul_apply,f.split,Matrix.one_apply]
  by_cases e : a = b
  · simp [e]
  simp [e,Ne.symm e]

include s in
theorem into_projector (x y : L) (a : Fin (m x y)) :
    f.into h x y a ≫ f.projector h x = f.into h x y a := by
  classical
  unfold projector
  rw [Preadditive.comp_sum,Finset.sum_eq_single y]
  · simp [Preadditive.comp_sum,← Category.assoc,dual,ite_comp]
  · intro z _ ne
    rw [Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun b _ => by
      rw [← Category.assoc,s.orthogonal (Ne.symm ne) (f.into h x y a ≫ _),zero_comp]
  simp

include s in
theorem projector_out (x y : L) (b : Fin (d x y)) :
    f.projector h x ≫ h.out x y b = ∑ a, f.J x y b a • f.out h x y a := by
  classical
  unfold projector
  rw [Preadditive.sum_comp,Finset.sum_eq_single y]
  · simp only [Preadditive.sum_comp,Category.assoc,into_out,Linear.comp_smul,Category.comp_id]
  · intro z _ ne
    rw [Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun a _ => by
      rw [Category.assoc,s.orthogonal ne (f.into h x z a ≫ _),comp_zero]
  simp

include s in
theorem projector_matrix (x y : L) (b : Fin (d x y)) :
    f.projector h x ≫ h.out x y b = ∑ a, f.P x y b a • h.out x y a := by
  rw [projector_out f h s]
  simp only [P,Matrix.mul_apply,Finset.sum_smul,out,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

/-- With a single root path, the root projector factors through the endpoint. -/
theorem projector_root [DecidableEq L] {r w : L} (single : ∀ y, m r y = if y = w then 1 else 0)
    (a : Fin (m r w)) :
    f.projector h r = f.out h r w a ≫ f.into h r w a := by
  unfold projector
  rw [Finset.sum_eq_single w]
  · rw [Finset.sum_eq_single a]
    · intro b _ ne
      have q : m r w = 1 := by simp [single]
      exact (ne (Fin.ext (by omega))).elim
    simp
  · intro y _ ne
    have q : m r y = 0 := by simp [single,ne]
    exact Finset.sum_eq_zero fun b _ => by have := b.isLt; omega
  simp

variable {h} {g : Vertical V G R} (c : Crossing 𝕜 h g χ)

/-- One edge of a propagation tree. The zero entries outside the
vertical graph never have to be tested. -/
def Step (x v : L) : Prop :=
  R x v ∧ ∀ y z, R y z →
    f.P x y * Matrix.of (c.D x y v z) = Matrix.of (c.D x y v z) * f.P v z

/-- It suffices to reach vertices with a nonempty starting fibre. -/
def Reaches (r : L) : Prop :=
  ∀ x y, Fin (d x y) → Relation.ReflTransGen (f.Step c) r x

variable [X.Additive] [G.Additive] [G.Linear 𝕜]

omit [G.Additive] [G.Linear 𝕜] in
include s in
theorem direct_on {x v : L} (rv : R x v) (y z : L) (a : Fin (d x y)) :
    X.map (g.into x v) ≫ χ.hom.app (V x) ≫ G.map (h.out x y a) ≫ g.out y z =
      ∑ b, c.D x y v z a b • h.out v z b := by
  rw [c.direct,Preadditive.comp_sum,Finset.sum_eq_single v]
  · simp only [Preadditive.comp_sum,Linear.comp_smul,← Category.assoc,
      ← X.map_comp,g.dual x v rv,X.map_id,Category.id_comp]
  · intro w _ ne
    rw [Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun b _ => by
      rw [Linear.comp_smul,← Category.assoc,← X.map_comp,
        s.orthogonal (Ne.symm ne) (g.into x v ≫ _),X.map_zero,zero_comp,smul_zero]
  simp

omit [X.Additive] [G.Linear 𝕜] in
private theorem two_ext {A : C} {x : L} {u v : A ⟶ G.obj (X.obj (V x))}
    (b : ∀ y z a, u ≫ G.map (h.out x y a) ≫ g.out y z =
      v ≫ G.map (h.out x y a) ≫ g.out y z) : u = v := by
  have e (y : L) (a : Fin (d x y)) :
      u ≫ G.map (h.out x y a) = v ≫ G.map (h.out x y a) := by
    rw [← Category.comp_id (u ≫ _),← Category.comp_id (v ≫ _),← g.resolve y]
    simp only [Preadditive.comp_sum,← Category.assoc]
    exact Finset.sum_congr rfl fun z _ => by
      rw [Category.assoc u,Category.assoc v,b]
  rw [← Category.comp_id u,← Category.comp_id v,← G.map_id,← h.resolve]
  simp only [G.map_sum,G.map_comp,Preadditive.comp_sum,← Category.assoc,e]

include s in
theorem through {x v : L} (rv : f.Step c x v) :
    f.projector h v ≫ X.map (g.into x v) ≫ χ.hom.app (V x) =
      X.map (g.into x v) ≫ χ.hom.app (V x) ≫ G.map (f.projector h x) := by
  apply two_ext (h := h) (g := g)
  intro y z a
  simp only [Category.assoc]
  by_cases yz : R y z
  · rw [← Category.assoc (G.map _),← G.map_comp,
      projector_matrix f h s, direct_on s c rv.1]
    simp only [G.map_sum,G.map_smul,Preadditive.comp_sum,Preadditive.sum_comp,
      Linear.comp_smul,Linear.smul_comp,projector_matrix f h s,direct_on s c rv.1,
      Finset.smul_sum,smul_smul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul,← Finset.sum_smul]
    exact congrArg (· • h.out v z b) (congrFun (congrFun (rv.2 y z yz).symm a) b)
  simp only [(g.zero y z yz).2,comp_zero]

/-- Compatibility of a natural transformation with the generating
vertical translation. -/
def Compatible (u : Y ⟶ X) (a : G ⋙ Y ≅ Y ⋙ G)
    (b : G ⋙ X ≅ X ⋙ G) : Prop :=
  ∀ A, u.app (G.obj A) ≫ b.hom.app A = a.hom.app A ≫ G.map (u.app A)

include s in
theorem step_projector (p : X ⟶ X) (compat : Compatible p χ χ)
    {x v : L} (rv : f.Step c x v) (eq : p.app (V x) = f.projector h x) :
    p.app (V v) = f.projector h v := by
  have aux : p.app (V v) ≫ X.map (g.into x v) ≫ χ.hom.app (V x) =
      f.projector h v ≫ X.map (g.into x v) ≫ χ.hom.app (V x) := by
    rw [← Category.assoc (p.app _),← p.naturality,Category.assoc,compat,eq,through f s c rv]
  apply_fun (· ≫ χ.inv.app (V x) ≫ X.map (g.out x v)) at aux
  simpa only [Category.assoc,Iso.hom_inv_id_app_assoc,← X.map_comp,
    g.dual x v rv.1,X.map_id,Category.comp_id] using aux

include s in
theorem identify (p : X ⟶ X) (compat : Compatible p χ χ) {r : L} (paths : f.Reaches c r)
    (root : p.app (V r) = f.projector h r) (x : L) :
    p.app (V x) = f.projector h x := by
  suffices e : Relation.ReflTransGen (f.Step c) r x →
      p.app (V x) = f.projector h x by
    rw [← Category.comp_id (p.app _),← Category.comp_id (f.projector _ _),← h.resolve]
    simp only [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => by
      rw [e (paths x y b)]
  intro path
  induction path with
  | refl => exact root
  | tail _ rv ih => exact f.step_projector s c p compat rv ih

end Factors
end CatLib.Connection
