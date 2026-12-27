/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Boundary
public import CatLib.AlgebraicTopology.CategoricalGroup.Unit
public import CatLib.AlgebraicTopology.CategoricalGroup.Normalization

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

theorem SimplexFrame.unitIso_congr {κ : Type} [LinearOrder κ] {x y : SimplexFrame S κ} (h : x = y)

    (a : κ) : x.unitIso a =
      eqToIso (congrArg (fun z : SimplexFrame S κ => (z.edge a a le_rfl)) h) ≪≫
        y.unitIso a := by
  subst h
  simp

theorem SimplexFrame.unitIso_pullback {κ : Type} [LinearOrder κ] (x : SimplexFrame S ι)
    (f : κ →o ι) (a : κ) :
    (x.pullback f).unitIso a = x.unitIso (f a) :=
  rfl

namespace PartialSimplex

variable (Q : PartialSimplex D ι)

/-- Every vertex is among the tuples on which the simplex is given. -/
def HasVertices : Prop :=
  ∀ a : ι, Q.Mem (n := 0) ⟨fun _ => a, monotone_const⟩

variable {Q}

theorem mem_of_const (hv : Q.HasVertices) {n : ℕ} (f : Fin (n + 1) →o ι) {a : ι}
    (h : ∀ i, f i = a) : Q.Mem f := by
  have e : (⟨fun _ => a, monotone_const⟩ : Fin 1 →o ι).comp ⟨fun _ => 0, monotone_const⟩ = f :=
    OrderHom.ext _ _ (funext fun i => (h i).symm)
  exact e ▸ Q.mem_comp (n := 0) _ (hv a)


/-- Given composites on the new strictly increasing triples, there is a unital frame. -/
theorem exists_unital_frame (hv : Q.HasVertices)
    (e : ∀ i j : ι, i ≤ j → C) (he : Q.EdgesExtend e)
    (c₀ : ∀ {i j l : ι} (p : i < j) (q : j < l), ¬ Q.Mem (tripleMap p.le q.le) →
      S.Pairing (e i j p.le) (e j l q.le) (e i l (p.le.trans q.le)))
    :
    ∃ (t : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
        S.Pairing (e i j p) (e j l q) (e i l (p.trans q))),
      Q.FrameExtends ⟨e, t⟩ ∧ (SimplexFrame.mk e t).IsUnital ∧
        ∀ {i j l : ι} (p : i < j) (q : j < l) (hm : ¬ Q.Mem (tripleMap p.le q.le)),
          t p.le q.le = c₀ p q hm := by
  classical
  let y : ι → D.Simplex (Fin 1) := fun a => Q.simplex (n := 0) _ (hv a)
  let ε : ∀ a : ι, (e a a le_rfl) ≅ 𝟙_ C := fun a =>
    eqToIso ((he (n := 0) _ (hv a) 0 0 le_rfl).symm) ≪≫
      (y a).toFrame.unitIso 0
  have HL : ∀ (a b : ι) (h : a ≤ b), ∃ c : S.Pairing (e a a le_rfl) (e a b h) (e a b h),
      S.hom c = unitEdgeLeft (ε a) _ :=
    fun a b h => S.onto _
  have HR : ∀ (a b : ι) (h : a ≤ b), ∃ c : S.Pairing (e a b h) (e b b le_rfl) (e a b h),
      S.hom c = unitEdgeRight (ε b) _ :=
    fun a b h => S.onto _
  choose cL hL using HL
  choose cR hR using HR
  let V : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l),
      S.Pairing (e i j p) (e j l q) (e i l (p.trans q)) →
        Prop := fun {i j l} p q c =>
    (∀ h : i < j ∧ j < l, ∀ hm, c = c₀ h.1 h.2 hm) ∧
      (∀ h : i = j, HEq c (cL i l (p.trans q))) ∧
        (∀ h : j = l, i ≠ j → HEq c (cR i l (p.trans q)))
  obtain ⟨t, ht, hV⟩ := Q.exists_frameExtends e he V (fun {i j l} p q hm => by
    rcases eq_or_lt_of_le p with rfl | p'
    · exact ⟨cL i l q, fun h => absurd h.1 (lt_irrefl _), fun _ => HEq.rfl,
        fun _ h => absurd rfl h⟩
    rcases eq_or_lt_of_le q with rfl | q'
    · exact ⟨cR i j p, fun h => absurd h.2 (lt_irrefl _),
        fun h => absurd h p'.ne, fun _ _ => HEq.rfl⟩
    · exact ⟨c₀ p' q' hm, fun _ _ => rfl, fun h => absurd h p'.ne,
        fun h _ => absurd h q'.ne⟩)
  have hε : ∀ a : ι, (SimplexFrame.mk e t).unitIso a = ε a := fun a =>
    ((SimplexFrame.mk e t).unitIso_pullback ⟨fun _ : Fin 1 => a, monotone_const⟩
      0).symm.trans
        (SimplexFrame.unitIso_congr (ht (n := 0) _ (hv a)) 0)
  refine ⟨t, ht, fun {a b} h => ⟨?_, ?_⟩,
    fun p q hm => (hV p.le q.le hm).1 ⟨p, q⟩ hm⟩
  · by_cases hm : Q.Mem (tripleMap (le_refl a) h)
    · have e₁ : (tripleMap (le_refl a) h).comp
          (quadMap (a := (0 : Fin 3)) (le_refl 0) (le_refl 0) (show (0 : Fin 3) ≤ 2 by decide)) =
            quadMap (le_refl a) le_rfl h :=
        OrderHom.ext _ _ (funext fun s => by fin_cases s <;> rfl)
      exact SimplexFrame.cls_eq_unitEdgeLeft _ h
        ((SimplexFrame.mk e t).square_of_pullback_eq (ht _ (e₁ ▸ Q.mem_comp _ hm))
          (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide))
    · rw [hε a, ← hL a b h]
      exact congrArg S.hom (eq_of_heq ((hV _ _ hm).2.1 rfl))
  · by_cases hm : Q.Mem (tripleMap h (le_refl b))
    · have e₁ : (tripleMap h (le_refl b)).comp
          (quadMap (a := (0 : Fin 3)) (show (0 : Fin 3) ≤ 2 by decide) (le_refl 2) (le_refl 2)) =
            quadMap h (le_refl b) le_rfl :=
        OrderHom.ext _ _ (funext fun s => by fin_cases s <;> rfl)
      exact SimplexFrame.cls_eq_unitEdgeRight _ h
        ((SimplexFrame.mk e t).square_of_pullback_eq (ht _ (e₁ ▸ Q.mem_comp _ hm))
          (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide))
    · have hab : a ≠ b := fun hab => hm (mem_of_const hv _ (a := b) fun i => by
        fin_cases i <;> simp [tripleMap, hab])
      rw [hε b, ← hR a b h]
      exact congrArg S.hom (eq_of_heq ((hV _ _ hm).2.2 rfl hab))

/-- A unital frame that extends, with commutative new strictly increasing squares, carries
associativity isomorphisms that extend. -/
theorem exists_preExtends_of_square {x : SimplexFrame S ι}
    (hu : x.IsUnital) (hf : Q.FrameExtends x)
    (hsq : ∀ {i j l m : ι} (p : i < j) (q : j < l) (r : l < m),
      ¬ Q.Mem (quadMap p.le q.le r.le) → x.Square p.le q.le r.le) :
    ∃ y : PreSimplex S ι, y.toSimplexFrame = x ∧ Q.PreExtends y := by
  refine Q.exists_preExtends x hf fun {i j l m} p q r hm => ?_
  rw [x.nonempty_tetrahedron_iff p q r]
  rcases eq_or_lt_of_le p with h | p'
  · exact hu.square p q r (Or.inl h)
  rcases eq_or_lt_of_le q with h | q'
  · exact hu.square p q r (Or.inr (Or.inl h))
  rcases eq_or_lt_of_le r with h | r'
  · exact hu.square p q r (Or.inr (Or.inr h))
  exact hsq p' q' r' hm

theorem defect_eq_one_of_mem {y : PreSimplex S ι} (hy : Q.PreExtends y)
    {n : ℕ} {f : Fin (n + 1) →o ι} (hm : Q.Mem f) {i j l m o : Fin (n + 1)} (p : i ≤ j)
    (q : j ≤ l) (r : l ≤ m) (s : m ≤ o) : D.defect y (f i) (f j) (f l) (f m) (f o) = 1 := by
  rw [← D.pullback y f p q r s, hy f hm]
  exact (Q.simplex f hm).pentagon p q r s

/-- Rescaling away from the given quadruples keeps the data extending. -/
theorem preExtends_rescale {y : PreSimplex S ι} (hy : Q.PreExtends y)
    {β : ι → ι → ι → ι → A}
    (hβ : ∀ {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m),
      Q.Mem (quadMap p q r) → β i j l m = 1) : Q.PreExtends (y.rescale β) := by
  intro n f hf
  rw [← hy f hf]
  refine PreSimplex.ext' rfl fun {i j l m} p q r => heq_of_eq ?_
  have e₁ : f.comp (quadMap p q r) = quadMap (f.monotone p) (f.monotone q) (f.monotone r) :=
    OrderHom.ext _ _ (funext fun s => by fin_cases s <;> rfl)
  change S.act (β (f i) (f j) (f l) (f m)) (y.tetrahedron (f.monotone p) (f.monotone q) (f.monotone r)) =
    y.tetrahedron (f.monotone p) (f.monotone q) (f.monotone r)
  rw [hβ _ _ _ (e₁ ▸ Q.mem_comp _ hf)]
  exact S.act_one _

/-- Data that extend, with no defect on the new strictly increasing
quintuples, give a simplex that extends. -/
theorem exists_extends_of_defect (hv : Q.HasVertices) {y : PreSimplex S ι}
    (hy : Q.PreExtends y)
    (h : ∀ {i j l m n : ι} (p : i < j) (q : j < l) (r : l < m) (s : m < n),
      ¬ Q.Mem (quintMap p.le q.le r.le s.le) → D.defect y i j l m n = 1) :
    ∃ z : D.Simplex ι, Q.Extends z ∧ z.toFrame = y.toSimplexFrame := by
  have hx : ∀ a : ι, D.defect y a a a a a = 1 := fun a =>
    defect_eq_one_of_mem (n := 0) (i := 0) (j := 0) (l := 0) (m := 0) (o := 0) hy (hv a)
      le_rfl le_rfl le_rfl le_rfl
  have hn : Q.PreExtends (D.normalise y) := by
    refine preExtends_rescale hy fun {i j l m} p q r hm => ?_
    unfold Pentagon.normaliser
    have key : ∀ {a b c d o : Fin 4}, a ≤ b → b ≤ c → c ≤ d → d ≤ o →
        D.defect y (quadMap p q r a) (quadMap p q r b) (quadMap p q r c) (quadMap p q r d)
          (quadMap p q r o) = 1 := defect_eq_one_of_mem hy hm
    split_ifs
    · exact key (a := 0) (b := 0) (c := 0) (d := 2) (o := 3) (by decide) (by decide) (by decide)
        (by decide)
    · rw [show D.defect y i j j j m = 1 from key (a := 0) (b := 1) (c := 1) (d := 1) (o := 3)
        (by decide) (by decide) (by decide) (by decide), inv_one]
    · exact key (a := 0) (b := 1) (c := 2) (d := 2) (o := 2) (by decide) (by decide) (by decide)
        (by decide)
    · rfl
  have hall : ∀ {i j l m n : ι}, i ≤ j → j ≤ l → l ≤ m → m ≤ n →
      D.defect (D.normalise y) i j l m n = 1 := by
    intro i j l m n p q r s
    rcases eq_or_lt_of_le p with e₁ | p'
    · exact D.defect_normalise_of_eq y hx p q r s (Or.inl e₁)
    rcases eq_or_lt_of_le q with e₂ | q'
    · exact D.defect_normalise_of_eq y hx p q r s (Or.inr (Or.inl e₂))
    rcases eq_or_lt_of_le r with e₃ | r'
    · exact D.defect_normalise_of_eq y hx p q r s (Or.inr (Or.inr (Or.inl e₃)))
    rcases eq_or_lt_of_le s with e₄ | s'
    · exact D.defect_normalise_of_eq y hx p q r s (Or.inr (Or.inr (Or.inr e₄)))
    rw [D.defect_normalise_of_lt y p' q' r' s']
    by_cases hm : Q.Mem (quintMap p q r s)
    · exact defect_eq_one_of_mem (i := 0) (j := 1) (l := 2) (m := 3) (o := 4) hy hm
        (by decide) (by decide) (by decide) (by decide)
    · exact h p' q' r' s' hm
  exact ⟨⟨D.normalise y, hall⟩,
    Q.extends_of_preExtends hn, rfl⟩

end PartialSimplex

end CatLib.CategoricalGroup
