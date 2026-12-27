/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Extension
public import CatLib.CategoryTheory.Monoidal.SquarePentagon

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

section Solve
variable [IsGroupoid C]

variable {X₀₁ X₀₂ X₀₃ X₁₂ X₁₃ X₂₃ : C}

theorem exists_square_face₀ [Functor.IsEquivalence (tensorLeft X₀₁)] (a : X₀₁ ⊗ X₁₂ ⟶ X₀₂) (d : X₀₂ ⊗ X₂₃ ⟶ X₀₃)
    (b : X₀₁ ⊗ X₁₃ ⟶ X₀₃) :
    ∃ g : X₁₂ ⊗ X₂₃ ⟶ X₁₃, a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b := by
  refine ⟨(tensorLeft X₀₁).preimage ((α_ _ _ _).inv ≫ a ▷ X₂₃ ≫ d ≫ inv b), ?_⟩
  have h := (tensorLeft X₀₁).map_preimage ((α_ _ _ _).inv ≫ a ▷ X₂₃ ≫ d ≫ inv b)
  simp only [curriedTensor_obj_map] at h
  simp [h]

theorem exists_square_face₁ (a : X₀₁ ⊗ X₁₂ ⟶ X₀₂) (g : X₁₂ ⊗ X₂₃ ⟶ X₁₃)
    (b : X₀₁ ⊗ X₁₃ ⟶ X₀₃) :
    ∃ d : X₀₂ ⊗ X₂₃ ⟶ X₀₃, a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b :=
  ⟨inv (a ▷ X₂₃) ≫ (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b, by simp⟩

theorem exists_square_face₂ (a : X₀₁ ⊗ X₁₂ ⟶ X₀₂) (g : X₁₂ ⊗ X₂₃ ⟶ X₁₃)
    (d : X₀₂ ⊗ X₂₃ ⟶ X₀₃) :
    ∃ b : X₀₁ ⊗ X₁₃ ⟶ X₀₃, a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b :=
  ⟨inv (X₀₁ ◁ g) ≫ (α_ _ _ _).inv ≫ a ▷ X₂₃ ≫ d, by simp⟩

theorem exists_square_face₃ [Functor.IsEquivalence (tensorRight X₂₃)] (g : X₁₂ ⊗ X₂₃ ⟶ X₁₃) (d : X₀₂ ⊗ X₂₃ ⟶ X₀₃)
    (b : X₀₁ ⊗ X₁₃ ⟶ X₀₃) :
    ∃ a : X₀₁ ⊗ X₁₂ ⟶ X₀₂, a ▷ X₂₃ ≫ d = (α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b := by
  refine ⟨(tensorRight X₂₃).preimage ((α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b ≫ inv d), ?_⟩
  have h := (tensorRight X₂₃).map_preimage ((α_ _ _ _).hom ≫ X₀₁ ◁ g ≫ b ≫ inv d)
  simp only [Functor.flip_obj_map, curriedTensor_map_app] at h
  simp [h]

end Solve

namespace PartialSimplex

variable {ι : Type} [LinearOrder ι] {Q : PartialSimplex D ι} {e : ∀ i j : ι, i ≤ j → C}
/-- Some composite is given on a triple on which the simplex is given. -/
theorem nonempty_hom_of_mem
    (he : Q.EdgesExtend e) {a b c : ι} (p : a ≤ b) (q : b ≤ c) (hm : Q.Mem (tripleMap p q)) :
    Nonempty ((e a b p) ⊗ (e b c q) ⟶ (e a c (p.trans q))) := by
  have h : Nonempty (S.Pairing ((Q.simplex _ hm).edge 0 1 (by decide))
      ((Q.simplex _ hm).edge 1 2 (by decide)) ((Q.simplex _ hm).edge 0 2 (by decide))) :=
    ⟨(Q.simplex _ hm).triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide)⟩
  rw [he _ hm 0 1 (by decide), he _ hm 1 2 (by decide), he _ hm 0 2 (by decide)] at h
  exact h.map S.hom

/-- Two frames that extend have the same composites where the simplex is given. -/
theorem triangle_eq_of_mem
    {s s' : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
      S.Pairing (e i j p) (e j l q) (e i l (p.trans q))}
    (hs : Q.FrameExtends ⟨e, s⟩) (hs' : Q.FrameExtends ⟨e, s'⟩) {a b c : ι} (p : a ≤ b)
    (q : b ≤ c) (hm : Q.Mem (tripleMap p q)) : s p q = s' p q :=
  eq_of_heq (heq_frame_triangle ((hs _ hm).trans (hs' _ hm).symm) (i := 0) (j := 1) (l := 2)
    (by decide) (by decide))

/-- A unital frame with a given morphism on the only new strictly increasing triple. -/
theorem exists_frame_of_triple (hv : Q.HasVertices)
    (he : Q.EdgesExtend e) {a b c : ι} (p : a < b) (q : b < c)
    (hm : ¬ Q.Mem (tripleMap p.le q.le))
    (huniq : ∀ {i j l : ι} (p' : i < j) (q' : j < l), ¬ Q.Mem (tripleMap p'.le q'.le) →
      i = a ∧ j = b ∧ l = c)
    (f : (e a b p.le) ⊗ (e b c q.le) ⟶
      (e a c (p.le.trans q.le))) :
    ∃ (s : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
        S.Pairing (e i j p) (e j l q) (e i l (p.trans q))),
      Q.FrameExtends ⟨e, s⟩ ∧ (SimplexFrame.mk e s).IsUnital ∧
        S.hom (s p.le q.le) = f := by
  obtain ⟨c₁, hf⟩ := S.onto f
  obtain ⟨s, hs, hu, hc⟩ := exists_unital_frame hv e he
    (fun {i j l} p' q' hm' =>
      cast (by obtain ⟨rfl, rfl, rfl⟩ := huniq p' q' hm'; rfl) c₁)
  exact ⟨s, hs, hu,
    (congrArg S.hom (hc p q hm)).trans hf⟩

end PartialSimplex

open PartialSimplex

/-- The completion when frame, squares and pentagons are settled. -/
theorem exists_extends_of_frame {ι : Type} [LinearOrder ι] {Q : PartialSimplex D ι}
    {x : SimplexFrame S ι} (hv : Q.HasVertices)
    (hu : x.IsUnital) (hf : Q.FrameExtends x)
    (hsq : ∀ {i j l m : ι} (p : i < j) (q : j < l) (r : l < m),
      ¬ Q.Mem (quadMap p.le q.le r.le) → x.Square p.le q.le r.le)
    (hpent : ∀ {i j l m n : ι} (p : i < j) (q : j < l) (r : l < m) (s : m < n),
      ¬ Q.Mem (quintMap p.le q.le r.le s.le) → False) :
    ∃ z : D.Simplex ι, Q.Extends z := by
  obtain ⟨y, rfl, hy⟩ := exists_preExtends_of_square hu hf hsq
  obtain ⟨z, hz, -⟩ := exists_extends_of_defect hv hy
    fun p q r s hm => (hpent p q r s hm).elim
  exact ⟨z, hz⟩

end CatLib.CategoricalGroup
