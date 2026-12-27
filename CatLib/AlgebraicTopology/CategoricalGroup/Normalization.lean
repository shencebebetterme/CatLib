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

namespace Pentagon

variable (D) (x : PreSimplex S ι)

/-- The scalars that remove the defects on quintuples with a vertex repeated three times. -/
def normaliser (a b c d : ι) : A :=
  if a = b ∧ b < c then D.defect x a a a c d
  else if b = c ∧ a < b ∧ c < d then (D.defect x a b b b d)⁻¹
  else if c = d ∧ a < b ∧ b < c then D.defect x a b c c c
  else 1

/-- The data rescaled so that the pentagons with a repeated vertex hold. -/
def normalise : PreSimplex S ι :=
  x.rescale (D.normaliser x)

variable (hx : ∀ a : ι, D.defect x a a a a a = 1)

include hx

private theorem defect_self (a : ι) : D.defect (D.normalise x) a a a a a = 1 := by
  rw [normalise, D.rescale x _ le_rfl le_rfl le_rfl le_rfl]
  simp [normaliser, hx]

private theorem defect_four_left {a b : ι} (h : a ≤ b) : D.defect (D.normalise x) a a a a b = 1 := by
  have := D.cocycle (D.normalise x) (le_refl a) (le_refl a) (le_refl a) (le_refl a) h
  simpa [D.defect_self x hx] using this

private theorem defect_four_right {a b : ι} (h : a ≤ b) : D.defect (D.normalise x) a b b b b = 1 := by
  have := D.cocycle (D.normalise x) h (le_refl b) (le_refl b) (le_refl b) (le_refl b)
  simpa [D.defect_self x hx] using this

private theorem defect_three_left {a c d : ι} (p : a ≤ c) (q : c ≤ d) :
    D.defect (D.normalise x) a a a c d = 1 := by
  obtain rfl | h := eq_or_lt_of_le p
  · exact D.defect_four_left x hx q
  rw [normalise, D.rescale x _ le_rfl le_rfl p q]
  simp [normaliser, h, h.ne, (lt_of_lt_of_le h q), (lt_of_lt_of_le h q).ne]

private theorem defect_three_middle {a b d : ι} (p : a ≤ b) (q : b ≤ d) :
    D.defect (D.normalise x) a b b b d = 1 := by
  obtain rfl | h := eq_or_lt_of_le p
  · exact D.defect_four_left x hx q
  obtain rfl | h' := eq_or_lt_of_le q
  · exact D.defect_four_right x hx p
  rw [normalise, D.rescale x _ p le_rfl le_rfl q]
  simp [normaliser, h, h.ne, h', h'.ne]

private theorem defect_three_right {a b c : ι} (p : a ≤ b) (q : b ≤ c) :
    D.defect (D.normalise x) a b c c c = 1 := by
  obtain rfl | h := eq_or_lt_of_le p
  · have := D.cocycle (D.normalise x) (le_refl a) (le_refl a) q (le_refl c) (le_refl c)
    simpa [D.defect_three_left x hx q le_rfl] using this
  obtain rfl | h' := eq_or_lt_of_le q
  · exact D.defect_four_right x hx p
  rw [normalise, D.rescale x _ p q le_rfl le_rfl]
  simp [normaliser, h, h.ne, h', h'.ne, (h.trans h'), (h.trans h').ne]

/-- After normalising, every pentagon with a repeated vertex holds. -/
theorem defect_normalise_of_eq {i j l m n : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n)
    (h : i = j ∨ j = l ∨ l = m ∨ m = n) : D.defect (D.normalise x) i j l m n = 1 := by
  rcases h with rfl | rfl | rfl | rfl
  · have := D.cocycle (D.normalise x) (le_refl i) (le_refl i) q r s
    simpa [D.defect_three_left x hx (q.trans r) s, D.defect_three_left x hx q (r.trans s),
      D.defect_three_left x hx q r] using this
  · have := D.cocycle (D.normalise x) p (le_refl j) (le_refl j) r s
    simpa [D.defect_three_left x hx r s, D.defect_three_middle x hx p (r.trans s),
      D.defect_three_middle x hx p r] using this
  · have := D.cocycle (D.normalise x) p q (le_refl l) (le_refl l) s
    simpa [D.defect_three_middle x hx q s, D.defect_three_middle x hx (p.trans q) s,
      D.defect_three_right x hx p q] using this
  · have := D.cocycle (D.normalise x) p q r (le_refl m) (le_refl m)
    simpa [D.defect_three_right x hx q r, D.defect_three_right x hx (p.trans q) r,
      D.defect_three_right x hx p (q.trans r)] using this

omit hx in
/-- Normalising does not change the pentagons on five distinct vertices. -/
theorem defect_normalise_of_lt {i j l m n : ι} (p : i < j) (q : j < l) (r : l < m) (s : m < n) :
    D.defect (D.normalise x) i j l m n = D.defect x i j l m n := by
  rw [normalise, D.rescale x _ p.le q.le r.le s.le]
  simp [normaliser, p.ne, q.ne, r.ne, s.ne, (p.trans q).ne, (q.trans r).ne, (r.trans s).ne]
end Pentagon

end CatLib.CategoricalGroup
