/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Spheres
public import CatLib.CategoryTheory.Monoidal.CategoricalGroupSkeleton

@[expose] public section

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite

namespace Pentagon

variable {v : D.Simplex (Fin 1)}

open PartialSimplex

/-- Extend low-dimensional boundaries using only unitality and the square equations. -/
theorem exists_extends_fin {N : ℕ} (hN : N ≤ 4) {Q : PartialSimplex D (Fin N)}
    (hv : Q.HasVertices)
    (e : ∀ i j : Fin N, i ≤ j → C) (he : Q.EdgesExtend e)
    (c₀ : ∀ {i j l : Fin N} (p : i < j) (q : j < l), ¬ Q.Mem (tripleMap p.le q.le) →
      S.Pairing (e i j p.le) (e j l q.le) (e i l (p.le.trans q.le)))
    (hT : ∀ x : SimplexFrame S (Fin N), Q.FrameExtends x → x.edge = e →
      ∀ {i j l m : Fin N} (p : i < j) (q : j < l) (r : l < m),
        ¬ Q.Mem (quadMap p.le q.le r.le) → Nonempty (x.Tetrahedron p.le q.le r.le)) :
    ∃ z : D.Simplex (Fin N), Q.Extends z ∧ z.edge = e ∧
      ∀ {i j l : Fin N} (p : i < j) (q : j < l) (hm : ¬ Q.Mem (tripleMap p.le q.le)),
        HEq (z.triangle p.le q.le) (c₀ p q hm) := by
  obtain ⟨t, ht, hu, hc⟩ := PartialSimplex.exists_unital_frame hv e he c₀
  obtain ⟨y, hy, hy'⟩ := PartialSimplex.exists_preExtends_of_square hu ht
    fun {i j l m} p q r hm =>
      ((SimplexFrame.mk e t).nonempty_tetrahedron_iff p.le q.le r.le).1
        (hT _ ht rfl p q r hm)
  obtain ⟨z, hz, hz'⟩ := PartialSimplex.exists_extends_of_defect hv hy'
    fun {i j l m n} p q r s _ => by omega
  refine ⟨z, hz, congrArg SimplexFrame.edge (hz'.trans hy), fun p q hm => ?_⟩
  exact (PartialSimplex.heq_frame_triangle (hz'.trans hy) p.le q.le).trans
    (heq_of_eq (hc p q hm))

/-- The isomorphism class of a loop is the class of its edge. -/
def edgeValue (x : D.Simplex (Fin 2)) : Skeleton C :=
  toSkeleton (x.edge 0 1 (by decide))

theorem edgeValue_mul (y : D.Simplex (Fin 3)) :
    edgeValue (y.face 2) * edgeValue (y.face 0) = edgeValue (y.face 1) := by
  have := S.group.groupoid
  rw [edgeValue, edgeValue, edgeValue, ← Skeleton.toSkeleton_tensorObj]
  exact toSkeleton_eq_toSkeleton_iff.mpr
    ⟨asIso (S.hom (y.triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide)))⟩

theorem exists_edgeValue_eq (v : D.Simplex (Fin 1)) (g : Skeleton C) :
    ∃ x : D.Simplex (Fin 2), x.IsSphere v ∧ edgeValue x = g := by
  obtain ⟨e,h₁,h₀,he⟩ := exists_edge_δ_eq (D := D) v v ((fromSkeleton C).obj g)
  have h : v = SSet.constSimplex (X := D.nerve) v 0 := by
    change v = v.pullback D ⟨fun _ => 0, monotone_const⟩
    exact congrArg (v.pullback D) (show OrderHom.id = _ from Subsingleton.elim _ _)
  refine ⟨e, fun i => ?_, ?_⟩
  · fin_cases i
    · exact h₀.trans h
    · exact h₁.trans h
  · exact (congrArg toSkeleton he).trans (toSkeleton_fromSkeleton_obj _)

/-- **A loop with trivial class bounds.** -/
theorem exists_face_eq_of_edgeValue_eq_one {x : D.Simplex (Fin 2)}
    (hx : x.IsSphere v) (h : edgeValue x = 1) :
    ∃ y : D.Simplex (Fin 3), y.face 2 = x ∧ ∀ i ≠ 2, y.face i = Simplex.const v _ := by
  classical
  let E₀ := v.edge 0 0 le_rfl
  let e : ∀ i j : Fin 3, i ≤ j → C := fun i j _ =>
    if i = 0 ∧ j = 1 then x.edge 0 1 (by decide) else E₀
  have hc : ∀ {i j l : Fin 3} (p : i < j) (q : j < l),
      Nonempty (S.Pairing (e i j p.le) (e j l q.le) (e i l (p.le.trans q.le))) := by
    intro i j l p q
    obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 := by omega
    obtain ⟨f⟩ := toSkeleton_eq_toSkeleton_iff.mp
      (show toSkeleton (x.edge 0 1 (by decide)) = toSkeleton (𝟙_ C) from h)
    exact ⟨(S.onto (f.hom ▷ E₀ ≫ (λ_ E₀).hom)).choose⟩
  have he : (sphereCap x hx).EdgesExtend e := by
    intro n f ⟨u, hu⟩ i j p
    have hp := f.monotone p
    by_cases hl : ∀ a, f a ≠ Fin.last 2
    · refine (Simplex.edge_congr (dite_eq_left hl) p).trans ?_
      change x.edge ((f i).castPred (hl i)) ((f j).castPred (hl j)) _ = _
      by_cases hij : f i = 0 ∧ f j = 1
      · simp only [e, hij.1, hij.2]
        rfl
      · simp only [e, ite_eq_right hij]
        have h₁ := hl i
        have h₂ := hl j
        obtain ⟨w, hw⟩ := exists_ne ((f i).castPred (hl i))
        refine hx.edge_eq _ hw.symm (ne_of_eq_of_ne ?_ hw.symm)
        simp only [Fin.ext_iff, Fin.val_last, ne_eq, Fin.coe_castPred] at hij h₁ h₂ ⊢
        rw [Fin.le_def] at hp
        simp only [Fin.val_zero, Fin.val_one] at hij
        omega
    · push Not at hl
      obtain ⟨a, ha⟩ := hl
      refine (Simplex.edge_congr (dite_eq_right fun h => h a ha) p).trans ?_
      have h₁ := hu a
      have h₂ := hu i
      have h₃ := hu j
      have hn : ¬(f i = 0 ∧ f j = 1) := fun ⟨e₁, e₂⟩ => by
        rw [ha] at h₁
        rw [e₁] at h₂
        rw [e₂] at h₃
        fin_cases u <;> simp_all
      simp only [e, ite_eq_right hn]
      rfl
  obtain ⟨z, hz, -, -⟩ := exists_extends_fin (Q := sphereCap x hx) (by norm_num)
    (hasVertices_sphereCap hx) e he (fun p q _ => Classical.choice (hc p q))
    (fun _ _ _ {i j l m} p q r _ => by omega)
  exact ⟨z, face_eq_of_extends_sphereCap hz⟩

theorem fundamentalGroup (v : D.Simplex (Fin 1)) :
    Nonempty (HomotopyGroup.Pi 1 (SSet.toTop.obj D.nerve)
      (SSet.realizationPoint (X := D.nerve) v) ≃* Skeleton C) := by
  have := D.kanComplex
  let := S.group.objectGroup
  refine SSet.nonempty_pi_mulEquiv (X := D.nerve) (n := 0) (v := v)
    (fun s => edgeValue (D := D) s.1) ?_ ?_ ?_
  · intro g
    obtain ⟨x,hx,he⟩ := exists_edgeValue_eq v g
    exact ⟨⟨x,hx⟩,he⟩
  · intro y _ a b c ha hb hc
    rw [← ha, ← hb, ← hc]
    exact edgeValue_mul (D := D) y
  · intro s hs
    exact exists_face_eq_of_edgeValue_eq_one (D := D) s.2 hs

end Pentagon
end CatLib.CategoricalGroup
