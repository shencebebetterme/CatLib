/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.LowerHorns
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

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

open PartialSimplex CategoryTheory.Limits

theorem exists_extends_horn₄ {i : Fin 5}
    (g : (Λ[4, i] : SSet.{max u b c}) ⟶ D.nerve) :
    ∃ z, (ofHom g).Extends z := by
  have := S.group.groupoid
  have : ∀ X : C, (tensorLeft X).IsEquivalence := fun X =>
    (S.group.invertible X).isEquivalence_tensorLeft
  have : ∀ X : C, (tensorRight X).IsEquivalence := fun X =>
    (S.group.invertible X).isEquivalence_tensorRight
  have hv := hasVertices_ofHom_horn g (by decide)
  obtain ⟨e, he, -⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => (𝟙_ C)
  have hT : ∀ {a b c : Fin 5} (p : a ≤ b) (q : b ≤ c), (ofHom g).Mem (tripleMap p q) :=
    fun {a b c} p q => by
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, j ∉ ({i, a, b, c} : Finset (Fin 5)) :=
        Finset.exists_mem_notMem_of_card_lt_card (by
          have := Finset.card_le_four (a := i) (b := a) (c := b) (d := c)
          rw [Finset.card_fin]
          omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact (mem_ofHom_horn_iff g _).2 ⟨j, hj.1, fun s => by
        fin_cases s <;> simp [tripleMap, Ne.symm hj.2.1, Ne.symm hj.2.2.1, Ne.symm hj.2.2.2]⟩
  obtain ⟨s, hs, hu, -⟩ := exists_unital_frame hv e he
    (fun p q hm => (hm (hT _ _)).elim)
  have hQ : ∀ {a b c d : Fin 5} (p : a ≤ b) (q : b ≤ c) (r : c ≤ d) (j : Fin 5), j ≠ i →
      (∀ s, ![a, b, c, d] s ≠ j) → (ofHom g).Mem (quadMap p q r) := fun _ _ _ j hj hs =>
    (mem_ofHom_horn_iff g _).2 ⟨j, hj, hs⟩
  have sq : ∀ (a b c d : Fin 5) (h : a ≤ b ∧ b ≤ c ∧ c ≤ d) (j : Fin 5), j ≠ i →
      (∀ t, ![a, b, c, d] t ≠ j) → (SimplexFrame.mk e s).Square h.1 h.2.1 h.2.2 :=
    fun a b c d h j hj ht => (SimplexFrame.mk e s).square_of_pullback_eq
      (hs _ (hQ h.1 h.2.1 h.2.2 j hj ht)) (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
        (by decide) (by decide)
  have hsq : ∀ {a b c d : Fin 5} (p : a < b) (q : b < c) (r : c < d),
      ¬ (ofHom g).Mem (quadMap p.le q.le r.le) →
        (SimplexFrame.mk e s).Square p.le q.le r.le := by
    intro a b c d p q r hm
    have hj : ∀ j, j ≠ i → ¬ ∀ t, ![a, b, c, d] t ≠ j := fun j hj ht => hm (hQ _ _ _ j hj ht)
    obtain ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ :
      (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨ (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4) ∨
        (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4) ∨ (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4) ∨
          (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) := by omega
    · obtain rfl : i = 0 := by_contra fun h => hj 0 (Ne.symm h) (by decide)
      exact square_of_squares₀ (sq 0 2 3 4 (by decide) 1 (by decide) (by decide))
        (sq 0 1 3 4 (by decide) 2 (by decide) (by decide))
        (sq 0 1 2 4 (by decide) 3 (by decide) (by decide))
        (sq 0 1 2 3 (by decide) 4 (by decide) (by decide))
    · obtain rfl : i = 1 := by_contra fun h => hj 1 (Ne.symm h) (by decide)
      exact square_of_squares₁ (sq 1 2 3 4 (by decide) 0 (by decide) (by decide))
        (sq 0 1 3 4 (by decide) 2 (by decide) (by decide))
        (sq 0 1 2 4 (by decide) 3 (by decide) (by decide))
        (sq 0 1 2 3 (by decide) 4 (by decide) (by decide))
    · obtain rfl : i = 2 := by_contra fun h => hj 2 (Ne.symm h) (by decide)
      exact square_of_squares₂ (sq 1 2 3 4 (by decide) 0 (by decide) (by decide))
        (sq 0 2 3 4 (by decide) 1 (by decide) (by decide))
        (sq 0 1 2 4 (by decide) 3 (by decide) (by decide))
        (sq 0 1 2 3 (by decide) 4 (by decide) (by decide))
    · obtain rfl : i = 3 := by_contra fun h => hj 3 (Ne.symm h) (by decide)
      exact square_of_squares₃ (sq 1 2 3 4 (by decide) 0 (by decide) (by decide))
        (sq 0 2 3 4 (by decide) 1 (by decide) (by decide))
        (sq 0 1 3 4 (by decide) 2 (by decide) (by decide))
        (sq 0 1 2 3 (by decide) 4 (by decide) (by decide))
    · obtain rfl : i = 4 := by_contra fun h => hj 4 (Ne.symm h) (by decide)
      exact square_of_squares₄ (sq 1 2 3 4 (by decide) 0 (by decide) (by decide))
        (sq 0 2 3 4 (by decide) 1 (by decide) (by decide))
        (sq 0 1 3 4 (by decide) 2 (by decide) (by decide))
        (sq 0 1 2 4 (by decide) 3 (by decide) (by decide))
  obtain ⟨y, hy, hpre⟩ := exists_preExtends_of_square hu hs hsq
  have uniq : ∀ a b c d o : Fin 5, a < b → b < c → c < d → d < o →
      a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ o = 4 := by intros; omega
  let z := D.defect y 0 1 2 3 4
  let β : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A := fun a b c d =>
    if (a < b ∧ b < c ∧ c < d) ∧ a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i then
      (if i.val % 2 = 0 then z else z⁻¹) else 1
  have hβ : ∀ {a b c d : Fin 5} (p : a ≤ b) (q : b ≤ c) (r : c ≤ d),
      (ofHom g).Mem (quadMap p q r) → β a b c d = 1 := by
    intro a b c d p q r hm
    refine ite_eq_right fun h => ?_
    obtain ⟨j, hj, ht⟩ := (mem_ofHom_horn_iff g _).1 hm
    have h₀ : a ≠ j := ht 0
    have h₁ : b ≠ j := ht 1
    have h₂ : c ≠ j := ht 2
    have h₃ : d ≠ j := ht 3
    omega
  obtain ⟨x, hx', -⟩ := exists_extends_of_defect hv (preExtends_rescale hpre hβ)
    (fun {a b c d o : Fin 5} p q r u _ => by
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := uniq a b c d o p q r u
      rw [D.rescale y β p.le q.le r.le u.le]
      fin_cases i <;> simp [β, z])
  exact ⟨x, hx'⟩

theorem exists_extends_horn_of_le {n : ℕ} (hn : 4 ≤ n)
    {i : Fin (n + 2)} (g : (Λ[n + 1, i] : SSet.{max u b c}) ⟶ D.nerve) :
    ∃ z, (ofHom g).Extends z := by
  have hv := hasVertices_ofHom_horn g (le_trans (by decide) hn)
  have hM : ∀ {m : ℕ}, m < n → ∀ f : Fin (m + 1) →o Fin (n + 2), (ofHom g).Mem f := by
    intro m hm f
    change SSet.stdSimplex.objMk f ∈ (SSet.horn (n + 1) i).obj (op ⦋m⦌)
    rw [SSet.horn_obj_eq_univ i m (by omega)]
    trivial
  obtain ⟨e, he, -⟩ := (ofHom g).exists_edgesExtend fun _ _ _ => (𝟙_ C)
  obtain ⟨s, hs, hu, -⟩ := exists_unital_frame hv e he
    (fun p q hm => (hm (hM (by omega) _)).elim)
  obtain ⟨y, hy, hpre⟩ := exists_preExtends_of_square hu hs
    fun p q r hm => (hm (hM (by omega) _)).elim
  obtain ⟨x, hx', -⟩ := exists_extends_of_defect hv hpre
    fun {a b c d o} p q r u hm => by
      by_cases h5 : 5 ≤ n
      · exact (hm (hM (by omega) _)).elim
      obtain rfl : n = 4 := by omega
      have hj : ∀ j : Fin 6, j ≠ i → ∃ t, ![a, b, c, d, o] t = j := fun j hj => by
        by_contra h
        exact hm ((mem_ofHom_horn_iff g _).2 ⟨j, hj, not_exists.1 h⟩)
      have key : ∀ (a b c d o : Fin 6) (_ : a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ o) (j : Fin 6), j ≠ i →
          (∀ t, ![a, b, c, d, o] t ≠ j) → D.defect y a b c d o = 1 :=
        fun a b c d o h j hj ht => defect_eq_one_of_mem
          (f := quintMap h.1 h.2.1 h.2.2.1 h.2.2.2) (i := 0) (j := 1) (l := 2) (m := 3) (o := 4)
          hpre ((mem_ofHom_horn_iff g _).2 ⟨j, hj, ht⟩) (by decide) (by decide) (by decide)
          (by decide)
      have co := D.cocycle y (i₀ := (0 : Fin 6)) (i₁ := 1) (i₂ := 2) (i₃ := 3) (i₄ := 4)
        (i₅ := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
      have six : ∀ a b c d o : Fin 6, a < b → b < c → c < d → d < o →
          (a = 1 ∧ b = 2 ∧ c = 3 ∧ d = 4 ∧ o = 5) ∨
            (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4 ∧ o = 5) ∨
            (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 4 ∧ o = 5) ∨
            (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 4 ∧ o = 5) ∨
            (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ o = 5) ∨
            (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 ∧ o = 4) := by
        intros
        omega
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        six a b c d o p q r u
      · obtain rfl : i = 0 := by_contra fun h => (hj 0 (Ne.symm h)).elim (by decide)
        simpa [
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co.symm
      · obtain rfl : i = 1 := by_contra fun h => (hj 1 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co
      · obtain rfl : i = 2 := by_contra fun h => (hj 2 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co.symm
      · obtain rfl : i = 3 := by_contra fun h => (hj 3 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co
      · obtain rfl : i = 4 := by_contra fun h => (hj 4 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 4 (by decide) 5 (by decide) (by decide)] using co.symm
      · obtain rfl : i = 5 := by_contra fun h => (hj 5 (Ne.symm h)).elim (by decide)
        simpa [
          key 1 2 3 4 5 (by decide) 0 (by decide) (by decide),
          key 0 2 3 4 5 (by decide) 1 (by decide) (by decide),
          key 0 1 3 4 5 (by decide) 2 (by decide) (by decide),
          key 0 1 2 4 5 (by decide) 3 (by decide) (by decide),
          key 0 1 2 3 5 (by decide) 4 (by decide) (by decide)] using co
  exact ⟨x, hx'⟩

/-- **The nerve of the categorical group with its scalar pentagons is a Kan complex.** -/
theorem Pentagon.kanComplex (D : Pentagon S) : SSet.KanComplex D.nerve := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  match n, i, f, hf with
  | 0, i, f, _ =>
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨SSet.stdSimplex.σ 0 ≫ f j hj, fun j' hj' => ?_⟩
    obtain rfl : j' = j := by omega
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  | n + 1, i, f, hf =>
    have ⟨z, hz⟩ : ∃ z, (ofHom hf.desc).Extends z := by
      match n, i, f, hf with
      | 0, i, f, hf => exact exists_extends_horn₂ hf.desc
      | 1, i, f, hf => exact exists_extends_horn₃ hf.desc
      | 2, i, f, hf => exact exists_extends_horn₄ hf.desc
      | n + 3, i, f, hf => exact exists_extends_horn_of_le (by omega) hf.desc
    refine ⟨SSet.yonedaEquiv.symm (z : D.nerve.obj (op ⦋n + 2⦌)), fun j hj => ?_⟩
    have e := ι_comp_symm_eq_of_extends hf.desc hz
    rw [← SSet.horn.IsCompatible.ι_desc hf j hj, ← e, ← Category.assoc, SSet.horn.ι_ι]


namespace PartialSimplex

/-- The partial simplex given by a simplex at each vertex. -/
def ofVertices {ι : Type} [LinearOrder ι] (v : ι → D.Simplex (Fin 1)) : PartialSimplex D ι where
  Mem f := ∀ s, f s = f 0
  mem_comp g hf s := (hf (g s)).trans (hf (g 0)).symm
  simplex f _ := (v (f 0)).pullback D ⟨fun _ => 0, monotone_const⟩
  simplex_comp f hf g := by
    change (v (f (g 0))).pullback D _ = ((v (f 0)).pullback D _).pullback D g
    rw [hf (g 0)]
    rfl

end PartialSimplex

/-- **Any object joins any two vertices of the nerve.** -/
theorem exists_simplex_edge
    (x y : D.Simplex (Fin 1)) (M : C) :
    ∃ z : D.Simplex (Fin 2), z.pullback D ⟨fun _ => 0, monotone_const⟩ = x ∧
      z.pullback D ⟨fun _ => 1, monotone_const⟩ = y ∧ z.edge 0 1 (Fin.zero_le _) = M := by
  let Q := ofVertices (![x, y] : Fin 2 → D.Simplex (Fin 1))
  have hv : Q.HasVertices := fun a s => rfl
  obtain ⟨e, he, hM⟩ := Q.exists_edgesExtend fun _ _ _ => M
  obtain ⟨t, ht, hu, -⟩ := exists_unital_frame hv e he
    (fun {a b c : Fin 2} p q _ => absurd (And.intro p q) (by omega))
  obtain ⟨p, hpf, hp⟩ := exists_preExtends_of_square hu ht
    fun {a b c d : Fin 2} p q r _ => by omega
  obtain ⟨z, hz, hze⟩ := exists_extends_of_defect hv hp
    fun {a b c d o : Fin 2} p q r s _ => by omega
  refine ⟨z, (hz (n := 0) _ (hv 0)).trans ?_, (hz (n := 0) _ (hv 1)).trans ?_, ?_⟩
  · exact congrArg (fun f => x.pullback D f) (OrderHom.ext _ _ (Subsingleton.elim _ _))
      |>.trans (rfl : x.pullback D OrderHom.id = x)
  · exact congrArg (fun f => y.pullback D f) (OrderHom.ext _ _ (Subsingleton.elim _ _))
      |>.trans (rfl : y.pullback D OrderHom.id = y)
  · have h : z.toFrame.edge 0 1 (Fin.zero_le _) = e 0 1 (Fin.zero_le _) := by rw [hze, hpf]
    exact h.trans (hM 0 1 _ fun h => absurd (h 1) (show (1 : Fin 2) ≠ 0 by decide))

/-- Any two vertices of the nerve are the ends of an edge with any given object. -/
theorem exists_edge_δ_eq
    (v w : D.nerve.obj (op ⦋0⦌)) (M : C) :
    ∃ e : D.nerve.obj (op ⦋1⦌), D.nerve.δ 1 e = v ∧ D.nerve.δ 0 e = w ∧
      (show D.Simplex (Fin 2) from e).edge 0 1 (Fin.zero_le _) = M := by
  obtain ⟨e, h₀, h₁, h⟩ := exists_simplex_edge v w M
  refine ⟨e, Eq.trans ?_ h₀, Eq.trans ?_ h₁, h⟩
  · exact congrArg (fun f => e.pullback D f)
      (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))
  · exact congrArg (fun f => e.pullback D f)
      (OrderHom.ext _ _ (funext fun a => by fin_cases a; rfl))

/-- Any two vertices of the nerve are the ends of an edge. -/
theorem exists_δ_eq
    (v w : D.nerve.obj (op ⦋0⦌)) :
    ∃ e : D.nerve.obj (op ⦋1⦌), D.nerve.δ 1 e = v ∧ D.nerve.δ 0 e = w :=
  (exists_edge_δ_eq v w (𝟙_ C)).imp fun _ h => ⟨h.1, h.2.1⟩

end CatLib.CategoricalGroup
