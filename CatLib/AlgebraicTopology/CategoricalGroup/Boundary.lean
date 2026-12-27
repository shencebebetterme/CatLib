/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Products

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

variable (D ι) in
/-- A simplex given on the tuples of vertices that satisfy a predicate. -/
structure PartialSimplex where
  /-- The tuples on which it is given. -/
  Mem {n : ℕ} : (Fin (n + 1) →o ι) → Prop
  /-- They are closed under reindexing. -/
  mem_comp {n m : ℕ} {f : Fin (n + 1) →o ι} (g : Fin (m + 1) →o Fin (n + 1)) :
    Mem f → Mem (f.comp g)
  /-- The simplex on such a tuple. -/
  simplex {n : ℕ} (f : Fin (n + 1) →o ι) : Mem f → D.Simplex (Fin (n + 1))
  /-- Reindexing pulls back. -/
  simplex_comp {n m : ℕ} (f : Fin (n + 1) →o ι) (hf : Mem f) (g : Fin (m + 1) →o Fin (n + 1)) :
    simplex (f.comp g) (mem_comp g hf) = (simplex f hf).pullback D g

namespace PartialSimplex

variable (P : PartialSimplex D ι)

/-- The objects `e` on the pairs extend the partial simplex. -/
def EdgesExtend (e : ∀ i j : ι, i ≤ j → C) : Prop :=
  ∀ {n : ℕ} (f : Fin (n + 1) →o ι) (hf : P.Mem f) (i j : Fin (n + 1)) (h : i ≤ j),
    (P.simplex f hf).edge i j h = e (f i) (f j) (f.monotone h)

/-- The frame extends the partial simplex. -/
def FrameExtends (x : SimplexFrame S ι) : Prop :=
  ∀ {n : ℕ} (f : Fin (n + 1) →o ι) (hf : P.Mem f), x.pullback f = (P.simplex f hf).toFrame

/-- The data extend the partial simplex. -/
def PreExtends (x : PreSimplex S ι) : Prop :=
  ∀ {n : ℕ} (f : Fin (n + 1) →o ι) (hf : P.Mem f), x.pullback f = (P.simplex f hf).toPre

/-- The simplex extends the partial simplex. -/
def Extends (x : D.Simplex ι) : Prop :=
  ∀ {n : ℕ} (f : Fin (n + 1) →o ι) (hf : P.Mem f), x.pullback D f = P.simplex f hf

end PartialSimplex

/-- The pair of two comparable vertices. -/
def pairMap {a b : ι} (p : a ≤ b) : Fin 2 →o ι :=
  ⟨![a, b], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i; exact p⟩

/-- The triple of three comparable vertices. -/
def tripleMap {a b c : ι} (p : a ≤ b) (q : b ≤ c) : Fin 3 →o ι :=
  ⟨![a, b, c], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> assumption⟩

/-- The quadruple of four comparable vertices. -/
def quadMap {a b c d : ι} (p : a ≤ b) (q : b ≤ c) (r : c ≤ d) : Fin 4 →o ι :=
  ⟨![a, b, c, d], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> assumption⟩

/-- The quintuple of five comparable vertices. -/
def quintMap {a b c d e : ι} (p : a ≤ b) (q : b ≤ c) (r : c ≤ d) (s : d ≤ e) : Fin 5 →o ι :=
  ⟨![a, b, c, d, e], Fin.monotone_iff_le_succ.2 fun i => by fin_cases i <;> assumption⟩

namespace PartialSimplex

variable (P : PartialSimplex D ι)

theorem simplex_congr {n : ℕ} {f g : Fin (n + 1) →o ι} (h : f = g) (hf : P.Mem f) :
    P.simplex f hf = P.simplex g (h ▸ hf) := by
  subst h
  rfl

theorem edge_eq {n : ℕ} (f : Fin (n + 1) →o ι) (hf : P.Mem f) (i j : Fin (n + 1)) (h : i ≤ j) :
    (P.simplex f hf).edge i j h =
      (P.simplex (f.comp (pairMap h)) (P.mem_comp _ hf)).edge 0 1 (Fin.zero_le _) := by
  rw [P.simplex_comp]
  rfl

theorem mem_pair {n : ℕ} {f : Fin (n + 1) →o ι} (hf : P.Mem f) {i j : Fin (n + 1)} (h : i ≤ j) :
    P.Mem (pairMap (f.monotone h)) := by
  have e : f.comp (pairMap h) = pairMap (f.monotone h) :=
    OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl)
  exact e ▸ P.mem_comp _ hf

/-- Some objects on the pairs extend the partial simplex, with any values elsewhere. -/
theorem exists_edgesExtend (e₀ : ∀ i j : ι, i ≤ j → C) :
    ∃ e, P.EdgesExtend e ∧ ∀ i j (h : i ≤ j), ¬ P.Mem (pairMap h) → e i j h = e₀ i j h := by
  classical
  refine ⟨fun i j h => if hm : P.Mem (pairMap h) then
    (P.simplex _ hm).edge 0 1 (Fin.zero_le _) else e₀ i j h, fun {n} f hf i j h => ?_,
    fun i j h hm => dite_eq_right hm⟩
  dsimp only
  rw [dite_eq_left (P.mem_pair hf h), P.edge_eq f hf i j h]
  exact congrArg (fun x : D.Simplex (Fin 2) => x.edge 0 1 (Fin.zero_le _))
    (P.simplex_congr (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl)) _)

theorem heq_triangle {x y : D.Simplex κ} (h : x = y) {i j l : κ} (p : i ≤ j) (q : j ≤ l) :
    HEq (x.triangle p q) (y.triangle p q) := by
  subst h
  rfl

theorem heq_tetrahedron {x y : D.Simplex κ} (h : x = y) {i j l m : κ} (p : i ≤ j) (q : j ≤ l)
    (r : l ≤ m) : HEq (x.tetrahedron p q r) (y.tetrahedron p q r) := by
  subst h
  rfl

theorem heq_frame_triangle {x y : SimplexFrame S κ} (h : x = y) {i j l : κ} (p : i ≤ j)
    (q : j ≤ l) : HEq (x.triangle p q) (y.triangle p q) := by
  subst h
  rfl

/-- Composites given on the triples on which nothing is prescribed give a frame that extends. -/
theorem exists_frameExtends (e : ∀ i j : ι, i ≤ j → C) (he : P.EdgesExtend e)
    (Q : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
      S.Pairing (e i j p) (e j l q) (e i l (p.trans q)) → Prop)
    (hQ : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), ¬ P.Mem (tripleMap p q) → ∃ c, Q p q c) :
    ∃ t : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
        S.Pairing (e i j p) (e j l q) (e i l (p.trans q)),
      P.FrameExtends ⟨e, t⟩ ∧
        ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), ¬ P.Mem (tripleMap p q) → Q p q (t p q) := by
  classical
  have H : ∀ (i j l : ι) (p : i ≤ j) (q : j ≤ l),
      ∃ c : S.Pairing (e i j p) (e j l q) (e i l (p.trans q)),
        (∀ hm : P.Mem (tripleMap p q),
          HEq c ((P.simplex _ hm).triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide))) ∧
        (¬ P.Mem (tripleMap p q) → Q p q c) := by
    intro i j l p q
    by_cases hm : P.Mem (tripleMap p q)
    · have h₁ := he _ hm 0 1 (by decide)
      have h₂ := he _ hm 1 2 (by decide)
      have h₃ := he _ hm 0 2 (by decide)
      refine ⟨cast (by
        congr 1) ((P.simplex _ hm).triangle (i := 0) (j := 1) (l := 2) (by decide) (by decide)),
        fun _ => cast_heq _ _, fun h => absurd hm h⟩
    · obtain ⟨c, hc⟩ := hQ p q hm
      exact ⟨c, fun h => absurd h hm, fun _ => hc⟩
  choose c hc using H
  refine ⟨fun {i j l} p q => c i j l p q, fun {n} f hf => ?_,
    fun {i j l} p q h => (hc i j l p q).2 h⟩
  refine SimplexFrame.ext' (funext fun i => funext fun j => funext fun h => (he f hf i j h).symm)
    fun {i j l} p q => ?_
  have e₁ : f.comp (tripleMap p q) = tripleMap (f.monotone p) (f.monotone q) :=
    OrderHom.ext _ _ (funext fun m => by fin_cases m <;> rfl)
  refine ((hc _ _ _ _ _).1 (e₁ ▸ P.mem_comp _ hf)).trans ?_
  refine (heq_triangle ((P.simplex_congr e₁ _).symm.trans (P.simplex_comp f hf _)) _ _).trans ?_
  rfl

/-- Associativity isomorphisms that exist on a frame that extends give data that extend. -/
theorem exists_preExtends (x : SimplexFrame S ι) (hx : P.FrameExtends x)
    (hT : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m), ¬ P.Mem (quadMap p q r) →
      Nonempty (x.Tetrahedron p q r)) :
    ∃ y : PreSimplex S ι, y.toSimplexFrame = x ∧ P.PreExtends y := by
  classical
  have H : ∀ (i j l m : ι) (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      ∃ a : x.Tetrahedron p q r, ∀ hm : P.Mem (quadMap p q r),
        HEq a ((P.simplex _ hm).tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide)
          (by decide) (by decide)) := by
    intro i j l m p q r
    by_cases hm : P.Mem (quadMap p q r)
    · have h : (P.simplex _ hm).toFrame = x.pullback (quadMap p q r) := (hx _ hm).symm
      exact ⟨cast (congrArg (fun z : SimplexFrame S (Fin 4) =>
          z.Tetrahedron (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide)) h)
        ((P.simplex _ hm).tetrahedron (by decide) (by decide) (by decide)),
        fun _ => cast_heq _ _⟩
    · exact ⟨(hT p q r hm).some, fun h => absurd h hm⟩
  choose a ha using H
  refine ⟨⟨x, fun {i j l m} p q r => a i j l m p q r⟩, rfl, fun {n} f hf => ?_⟩
  refine PreSimplex.ext' (hx f hf) fun {i j l m} p q r => ?_
  have e₁ : f.comp (quadMap p q r) = quadMap (f.monotone p) (f.monotone q) (f.monotone r) :=
    OrderHom.ext _ _ (funext fun s => by fin_cases s <;> rfl)
  refine (ha _ _ _ _ _ _ _ (e₁ ▸ P.mem_comp _ hf)).trans ?_
  refine (heq_tetrahedron ((P.simplex_congr e₁ _).symm.trans (P.simplex_comp f hf _)) _ _ _).trans
    ?_
  rfl

/-- Data that extend and satisfy the pentagon give a simplex that extends. -/
theorem extends_of_preExtends {x : D.Simplex ι} (h : P.PreExtends x.toPre) : P.Extends x :=
  fun f hf => Pentagon.Simplex.toPre_injective (h f hf)

end PartialSimplex

end CatLib.CategoricalGroup
