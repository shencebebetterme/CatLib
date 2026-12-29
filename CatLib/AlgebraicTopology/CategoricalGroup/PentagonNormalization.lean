/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:21:41 +08:00
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Normalization
public import CatLib.AlgebraicTopology.CategoricalGroup.Cochain

/-! # Normalizing the repeated vertices of an entire nerve
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroup.Pentagon

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v w b c
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A : Type w} [CommGroup A]
    {S : Products.{v,u,w,b,c} C A}

variable (D : Pentagon S) {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
    (x : PreSimplex S ι)

open Classical

/-- First correct the fully repeated pentagon at each vertex. -/
def fixVertices : PreSimplex S ι :=
  x.rescale fun i _ _ m => if i = m then D.defect x i i i i i else 1

theorem defect_fixVertices (i : ι) : D.defect (D.fixVertices x) i i i i i = 1 := by
  rw [fixVertices,D.rescale x _ le_rfl le_rfl le_rfl le_rfl]
  simp [div_eq_mul_inv,mul_assoc]

/-- Correct all repeated pentagons without changing any strictly
increasing tetrahedron. -/
def prepare : PreSimplex S ι := D.normalise (D.fixVertices x)

variable {i j l m n : ι}

theorem prepare_repeated (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n)
    (h : i = j ∨ j = l ∨ l = m ∨ m = n) :
    D.defect (D.prepare x) i j l m n = 1 :=
  D.defect_normalise_of_eq _ (D.defect_fixVertices x) p q r s h

theorem prepare_strict (p : i < j) (q : j < l) (r : l < m) (s : m < n) :
    D.defect (D.prepare x) i j l m n = D.defect x i j l m n := by
  rw [prepare,D.defect_normalise_of_lt _ p q r s,fixVertices,D.rescale _ _ p.le q.le r.le s.le]
  simp [((p.trans q).trans r).ne,(((p.trans q).trans r).trans s).ne,((q.trans r).trans s).ne]

theorem rescale_pullback (β : ι → ι → ι → ι → A) (f : κ →o ι) :
    (x.rescale β).pullback f =
      (x.pullback f).rescale (fun i j l m => β (f i) (f j) (f l) (f m)) := rfl

/-- The first correction commutes with order embeddings. -/
theorem fixVertices_pullback (f : κ ↪o ι) :
    D.fixVertices (x.pullback f.toOrderHom) = (D.fixVertices x).pullback f.toOrderHom := by
  rw [fixVertices,fixVertices,rescale_pullback]
  apply congrArg
  funext i j l m
  simp only [D.pullback x _ (le_refl i) (le_refl i) (le_refl i) (le_refl i),
    show ∀ a, f.toOrderHom a = f a from fun _ => rfl, f.injective.eq_iff]

theorem normaliser_pullback (f : κ ↪o ι) {i j l m : κ} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    D.normaliser (x.pullback f.toOrderHom) i j l m =
      D.normaliser x (f i) (f j) (f l) (f m) := by
  simp only [normaliser, f.injective.eq_iff, f.lt_iff_lt,
    D.pullback x _ le_rfl le_rfl (p.trans q) r, D.pullback x _ p le_rfl le_rfl (q.trans r),
    D.pullback x _ p q le_rfl le_rfl, show ∀ a, f.toOrderHom a = f a from fun _ => rfl]

theorem prepare_pullback (f : κ ↪o ι) :
    D.prepare (x.pullback f.toOrderHom) = (D.prepare x).pullback f.toOrderHom := by
  rw [prepare,fixVertices_pullback,prepare,normalise,normalise,rescale_pullback]
  refine PreSimplex.ext' rfl fun {i j l m} p q r => heq_of_eq ?_
  simp only [PreSimplex.rescale,D.normaliser_pullback (D.fixVertices x) f p q r]
  rfl

/-- Strict tetrahedral changes cancel on every pentagon with a repeated vertex. -/
theorem rescale_repeated (β : ι → ι → ι → ι → A)
    (h : ∀ {i j l m}, i ≤ j → j ≤ l → l ≤ m → (i = j ∨ j = l ∨ l = m) → β i j l m = 1)
    (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (t : i = j ∨ j = l ∨ l = m ∨ m = n) :
    D.defect (x.rescale β) i j l m n = D.defect x i j l m n := by
  rw [D.rescale _ β p q r s]
  rcases t with rfl|rfl|rfl|rfl
  · simp [h le_rfl q r (.inl rfl),h le_rfl q (r.trans s) (.inl rfl),
      h le_rfl (q.trans r) s (.inl rfl)]
  · simp [h p le_rfl r (.inr (.inl rfl)), h p le_rfl (r.trans s) (.inr (.inl rfl)),
      h le_rfl r s (.inl rfl)]
  · simp [h p q le_rfl (.inr (.inr rfl)), h (p.trans q) le_rfl s (.inr (.inl rfl)),
      h q le_rfl s (.inr (.inl rfl))]
  · simp [h (p.trans q) r le_rfl (.inr (.inr rfl)), h q r le_rfl (.inr (.inr rfl)),
      h p (q.trans r) le_rfl (.inr (.inr rfl))]

end CatLib.CategoricalGroup.Pentagon
