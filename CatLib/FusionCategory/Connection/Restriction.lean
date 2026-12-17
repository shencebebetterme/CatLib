/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 15:22:13 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Factors

/-! # Restriction of crossing matrices to a summand

A split summand commuting with the vertical functor inherits a new
horizontal basis. The direct and inverse crossings in this basis are
the two rectangular compressions of the original crossings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Connection

open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {𝕜 : Type*} [Field 𝕜] {L C : Type*} [Fintype L] [Category* C] [Preadditive C]
    [Linear 𝕜 C] {V : L → C} {X Y G : C ⥤ C} {d m : L → L → ℕ}
    {R : L → L → Prop} {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G}
    {h : Horizontal V X d} {g : Vertical V G R}

/-- A chosen horizontal retract with specified projected subspaces. -/
structure Cut (f : Factors 𝕜 d m) (h : Horizontal V X d)
    (χ : G ⋙ X ≅ X ⋙ G) (ψ : G ⋙ Y ≅ Y ⋙ G) where
  inc : Y ⟶ X
  proj : X ⟶ Y
  retract : inc ≫ proj = 𝟙 _
  compat : Factors.Compatible inc ψ χ
  projection : ∀ x, proj.app (V x) ≫ inc.app (V x) = f.projector h x

namespace Cut

variable {f : Factors 𝕜 d m} (r : Cut f h χ ψ) (s : Basis 𝕜 V)

@[reassoc] theorem section_app (A : C) : r.inc.app A ≫ r.proj.app A = 𝟙 _ :=
  congrArg (fun p => NatTrans.app p A) r.retract

/-- The compressed matrix units. -/
def horizontal (s : Basis 𝕜 V) : Horizontal V Y m where
  into x y a := f.into h x y a ≫ r.proj.app (V x)
  out x y a := r.inc.app (V x) ≫ f.out h x y a
  dual x y a b := by
    rw [Category.assoc,← Category.assoc (r.proj.app _),r.projection,
      ← Category.assoc,f.into_projector h s,f.dual]
  resolve x := by
    simp only [← Category.assoc,← Preadditive.sum_comp]
    simp only [Category.assoc,← Preadditive.comp_sum]
    change r.inc.app (V x) ≫ f.projector h x ≫ r.proj.app (V x) = 𝟙 _
    rw [← r.projection,Category.assoc,
      r.section_app,Category.comp_id,r.section_app]

include s in
theorem expand (x y : L) (b : Fin (d x y)) :
    r.inc.app (V x) ≫ h.out x y b =
      ∑ a, f.J x y b a • (r.horizontal s).out x y a := by
  rw [← Category.id_comp (r.inc.app _ ≫ _),← r.section_app (V x),
    Category.assoc,← Category.assoc (r.proj.app _),r.projection,f.projector_out h s]
  simp only [horizontal,Preadditive.comp_sum,Linear.comp_smul]

theorem inv_compat (A : C) :
    ψ.inv.app A ≫ r.inc.app (G.obj A) = G.map (r.inc.app A) ≫ χ.inv.app A := by
  apply (cancel_mono (χ.hom.app A)).mp
  rw [Category.assoc,r.compat,← Category.assoc,Iso.inv_hom_id_app,Category.id_comp,
    Category.assoc,Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

variable (c : Crossing 𝕜 h g χ) [G.Additive] [G.Linear 𝕜]

theorem direct (x y z : L) (a : Fin (m x y)) :
    ψ.hom.app (V x) ≫ G.map ((r.horizontal s).out x y a) ≫ g.out y z =
      ∑ v, ∑ b, (f.I x y * Matrix.of (c.D x y v z) * f.J v z) a b •
        (Y.map (g.out x v) ≫ (r.horizontal s).out v z b) := by
  change ψ.hom.app _ ≫ G.map (r.inc.app (V x) ≫ f.out h x y a) ≫ _ = _
  rw [G.map_comp,Category.assoc,← Category.assoc (ψ.hom.app _),← r.compat,
    Category.assoc,Factors.out]
  simp only [G.map_sum,G.map_smul,Preadditive.sum_comp,Preadditive.comp_sum,
    Linear.smul_comp,Linear.comp_smul,c.direct]
  have e (v : L) (t : Fin (d v z)) :
      r.inc.app (G.obj (V x)) ≫ X.map (g.out x v) ≫ h.out v z t =
        Y.map (g.out x v) ≫ ∑ b, f.J v z t b • (r.horizontal s).out v z b := by
    rw [← Category.assoc,← r.inc.naturality,Category.assoc,r.expand s]
  simp only [e,Preadditive.comp_sum,Linear.comp_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_comm];simp [mul_assoc]

theorem inverse (x v z : L) (b : Fin (m v z)) :
    ψ.inv.app (V x) ≫ Y.map (g.out x v) ≫ (r.horizontal s).out v z b =
      ∑ y, ∑ a, (f.I v z * Matrix.of (c.E x y v z) * f.J x y) b a •
        (G.map ((r.horizontal s).out x y a) ≫ g.out y z) := by
  change ψ.inv.app _ ≫ Y.map (g.out x v) ≫ r.inc.app (V v) ≫ f.out h v z b = _
  rw [← Category.assoc (Y.map _),r.inc.naturality,Category.assoc,
    ← Category.assoc (ψ.inv.app _),r.inv_compat,Category.assoc,Factors.out]
  simp only [Preadditive.comp_sum,Linear.comp_smul,c.inverse]
  have e (y : L) (t : Fin (d x y)) :
      G.map (r.inc.app (V x)) ≫ G.map (h.out x y t) ≫ g.out y z =
        G.map (∑ a, f.J x y t a • (r.horizontal s).out x y a) ≫ g.out y z := by
    rw [← Category.assoc,← G.map_comp,r.expand s]
  simp only [e,G.map_sum,G.map_smul,Preadditive.sum_comp,Linear.smul_comp,
    Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,Finset.sum_smul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_comm];simp [mul_assoc]

/-- Restrict both crossing directions, using the same split basis. -/
def restrict (c : Crossing 𝕜 h g χ) : Crossing 𝕜 (r.horizontal s) g ψ where
  D x y v z := f.I x y * Matrix.of (c.D x y v z) * f.J v z
  E x y v z := f.I v z * Matrix.of (c.E x y v z) * f.J x y
  d_zero x y v z ne a b := by
    simp [Matrix.mul_apply,c.d_zero x y v z ne]
  e_zero x y v z ne b a := by
    simp [Matrix.mul_apply,c.e_zero x y v z ne]
  direct := r.direct s c
  inverse := r.inverse s c

end Cut

/-- Every map at the root extends to a map of horizontal translations
commuting with the vertical action. This is fullness of the evaluation
functor on the indicated pair of objects. -/
def FullAt (A : C) (χ : G ⋙ X ≅ X ⋙ G) (ψ : G ⋙ Y ≅ Y ⋙ G) : Prop :=
  ∀ u : X.obj A ⟶ Y.obj A, ∃ η : X ⟶ Y, Factors.Compatible η χ ψ ∧ η.app A = u

/-- Evaluation distinguishes endomorphisms of a horizontal translation. -/
def FaithfulAt (A : C) (ψ : G ⋙ Y ≅ Y ⋙ G) : Prop :=
  ∀ η : Y ⟶ Y, Factors.Compatible η ψ ψ → η.app A = 𝟙 _ → η = 𝟙 _

omit [Preadditive C] in
theorem Factors.Compatible.comp {Z : C ⥤ C} {ζ : G ⋙ Z ≅ Z ⋙ G}
    {η : X ⟶ Y} {θ : Y ⟶ Z} (a : Factors.Compatible η χ ψ)
    (b : Factors.Compatible θ ψ ζ) : Factors.Compatible (η ≫ θ) χ ζ := by
  intro A
  rw [NatTrans.comp_app,NatTrans.comp_app,Category.assoc,b,← Category.assoc,
    a,Category.assoc,G.map_comp]

/-- Fullness at the root produces the two arrows of the retract. The
edge equations then identify its projector at every vertex. -/
theorem Factors.cut_of_root [X.Additive] [G.Additive] [G.Linear 𝕜] [DecidableEq L]
    (f : Factors 𝕜 d m) (s : Basis 𝕜 V) (c : Crossing 𝕜 h g χ)
    {r w : L} (paths : f.Reaches c r) (single : ∀ y, m r y = if y = w then 1 else 0)
    (iso : Y.obj (V r) ≅ V w)
    (inc : FullAt (V r) ψ χ) (proj : FullAt (V r) χ ψ) (faith : FaithfulAt (V r) ψ) :
    Nonempty (Cut f h χ ψ) := by
  let a : Fin (m r w) := ⟨0,by simp [single]⟩
  obtain ⟨u,hu,eu⟩ := inc (iso.hom ≫ f.into h r w a)
  obtain ⟨v,hv,ev⟩ := proj (f.out h r w a ≫ iso.inv)
  refine ⟨u,v,faith _ (hu.comp hv) ?_,hu,?_⟩
  · rw [NatTrans.comp_app,eu,ev,Category.assoc,← Category.assoc (f.into _ _ _ _),
      Factors.dual,ite_eq_left rfl,Category.id_comp,Iso.hom_inv_id]
  have base : (v ≫ u).app (V r) = f.projector h r := by
    rw [NatTrans.comp_app,eu,ev,Category.assoc,Iso.inv_hom_id_assoc,
      f.projector_root h single a]
  exact f.identify s c _ (hv.comp hu) paths base

end CatLib.Connection
