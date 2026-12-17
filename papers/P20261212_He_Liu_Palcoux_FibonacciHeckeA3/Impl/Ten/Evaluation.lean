/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Reduced
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Ten.Transport
public import CatLib.FusionCategory.IsotypicBasis

/-! # Evaluating composable pairs of path projections

Each binary vertex is a projection onto a single path.
The same path order evaluates the two parenthesizations. On the right
one obtains a coordinate vector. On the left naturality transports a
single matrix unit to the vertex of the third factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.RankTen.Path

open CategoryTheory MonoidalCategory MonoidalPreadditive Actions Semisimple
open scoped goldenRatio Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

abbrev Slot := Fin 3
abbrev pair (i j : Slot) := Shape.pair (block i) (block j)
abbrev edge (i j l : Slot) (p : Trail) := ok (block i) (label j) (label l) p

/-- Transport of the first projection of the pair, evaluated against
the second projection. -/
def colL (i j k l u : Slot) (a b p : Trail) : Z :=
  transfer (pair i j) (block u) (label u) (.node (label j) a (root j)) (root u)
    (route k) (label l) p b

def colR (u : Slot) (a b p : Trail) : Z :=
  if p = .node (label u) b a then Z.one else Z.zero

def count (i j k l : Slot) : ℕ :=
  ∑ v : Label, rank24.paths (word (label j)) (label i) v *
    rank24.paths (word (label k)) v (label l)

/-- A list of distinct admissible paths of the full cardinality. -/
def Enumerates {n : ℕ} (i j k l : Slot) (p : Fin n → Trail) : Prop :=
  count i j k l = n ∧ (∀ r, ok (pair i j) (label k) (label l) (p r)) ∧
    ∀ r s, p r = p s → r = s

instance {n : ℕ} (i j k l : Slot) (p : Fin n → Trail) :
    Decidable (Enumerates i j k l p) := by unfold Enumerates; infer_instance

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {M : Model C} (F : Family M)

abbrev obj (M : Model C) (i : Slot) := M.V (label i)
abbrev Hom₃ (M : Model C) (i j k l : Slot) :=
  ((obj M i ⊗ obj M j) ⊗ obj M k ⟶ obj M l)

abbrev Dimensions (M : Model C) : Prop :=
  ∀ i j k l, Module.finrank ℂ (Hom₃ M i j k l) = count i j k l

attribute [local instance] Model.simple

namespace Family

def vertex (i j l : Slot) (a : Trail) : obj M i ⊗ obj M j ⟶ obj M l :=
  (F i).proj (label j) (label l) a

def basis (i j : Slot) : Rows M (pair i j) (obj M i ⊗ obj M j) :=
  (F i).toRows.join (F j).toRows

variable {i j k l u : Slot} {n : ℕ} {p : Fin n → Trail}
    (indices : Enumerates i j k l p)

def read (i j k l : Slot) (p : Fin n → Trail) : Hom₃ M i j k l →ₗ[ℂ] (Fin n → ℂ) where
  toFun f r := simpleScalar ℂ (M.V (label l)) ((F.basis i j).inc (label k) (label l) (p r) ≫ f)
  map_add' := by intro x y; ext; simp [Preadditive.comp_add]
  map_smul' := by intro x y; ext; simp [Linear.comp_smul]

private theorem scalar (x : Label) (c : ℂ) :
    simpleScalar ℂ (M.V x) (c • 𝟙 _) = c :=
  (simpleScalar ℂ (M.V x)).apply_symm_apply c

include indices in
theorem read_surj : Function.Surjective (F.read i j k l p) := by
  intro w
  refine ⟨∑ r, w r • (F.basis i j).proj (label k) (label l) (p r),?_⟩
  funext r
  change simpleScalar ℂ (M.V (label l)) (_ ≫ ∑ s, _) = _
  rw [Preadditive.comp_sum,Finset.sum_eq_single r]
  · rw [Linear.comp_smul,(F.basis i j).dual _ _ _ _ (indices.2.1 r) (indices.2.1 r),
      ite_eq_left rfl,scalar]
  · intro s _ ne
    rw [Linear.comp_smul,(F.basis i j).dual _ _ _ _ (indices.2.1 r) (indices.2.1 s),
      ite_eq_right (fun h => ne (indices.2.2 r s h).symm),smul_zero]
  · simp

variable (dim : Dimensions M)

def evaluate (dim : Dimensions M) (indices : Enumerates i j k l p) :
    Hom₃ M i j k l ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofBijective (F.read i j k l p)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
       rw [dim i j k l,Module.finrank_pi, Fintype.card_fin,indices.1])).mpr
       (read_surj F indices),read_surj F indices⟩

theorem on_left (a b : Trail) (ha : edge i j u a) (hb : edge u k l b) :
    F.evaluate dim indices (F.vertex i j u a ▷ obj M k ≫ F.vertex u k l b) =
      fun r => val (colL i j k l u a b (p r)) := by
  funext r
  have e : (F.vertex i j u a) ▷ M.V 0 =
      (F.basis i j).proj 0 (label u) (.node (label j) a (root j)) ≫ (F u).inc 0 (label u) (root u) := by
    rw [(F u).first]
    exact (F i).toRows.root_pair (F j) a
  have s : ok (pair i j) 0 (label u) (.node (label j) a (root j)) := by
    simp only [ok,(F j).path,Bool.true_and]
    exact ha
  have q := (F.basis i j).transport (F u).toRows (F.vertex i j u a) s (F u).path e (route k)
    (routes k).1 (label l) (p r) b (by rw [(routes k).2.1];exact indices.2.1 r)
    (by rw [(routes k).2.1]; exact hb)
  rw [(routes k).2.1] at q
  exact (congrArg (simpleScalar ℂ (M.V (label l))) q).trans (scalar _ _)

theorem on_right (a b : Trail) (ha : edge j k u a) (hb : edge i u l b) :
    F.evaluate dim indices ((α_ (obj M i) (obj M j) (obj M k)).hom ≫
      obj M i ◁ F.vertex j k u a ≫ F.vertex i u l b) =
        fun r => val (colR u a b (p r)) := by
  funext r
  have s : ok (pair i j) (label k) (label l) (.node (label u) b a) :=
    Bool.and_eq_true_iff.mpr ⟨ha,hb⟩
  have q := (F.basis i j).dual _ _ _ _ (indices.2.1 r) s
  change simpleScalar ℂ (M.V (label l)) ((F.basis i j).inc _ _ (p r) ≫
    (F.basis i j).proj _ _ (.node (label u) b a)) = val (colR u a b (p r))
  rw [q,colR]
  split
  · simpa [val,Z.one] using scalar (M := M) (label l) 1
  · simp [val,Z.zero]

end Family
end CatLib.MoritaClassification.RankTen.Path
