/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Composition
public import CatLib.FusionCategory.Connection.Restriction
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Matrix

/-! # Composite horizontal blocks

The composite path basis is encoded by the intermediate vertex and
the first horizontal copy index. The appended elementary edge has
multiplicity at most one. We check the indexing by injectivity and
cardinality, then evaluate the product of elementary entries on demand.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Horizontal
open CategoryTheory Connection Flat AlgebraX5 AlgebraX5.Quad

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Vertex := Fin 28
abbrev Size := Vertex → Vertex → ℕ

def mid (w i : ℕ) : Vertex := Fin.ofNat 28 ((w >>> (11*i)) % 32)
def copy (w i : ℕ) : ℕ := (w >>> (11*i+5)) % 64

/-- The packed path list is a bijective enumeration. -/
structure Paths (d e f : Size) where
  words : Size
  valid : ∀ x y, ∀ i : Fin (f x y),
    copy (words x y) i < d x (mid (words x y) i) ∧ 0 < e (mid (words x y) i) y
  distinct : ∀ x y, ∀ i j : Fin (f x y),
    mid (words x y) i = mid (words x y) j →
    copy (words x y) i = copy (words x y) j → i = j
  count : ∀ x y, f x y = ∑ j, d x j * e j y

namespace Paths
variable {d e f : Size} (p : Paths d e f)

def decode (x y : Vertex) (i : Fin (f x y)) : Pair d e x y :=
  ⟨mid (p.words x y) i, ⟨_,(p.valid x y i).1⟩, ⟨0,(p.valid x y i).2⟩⟩

theorem bijective (x y : Vertex) : Function.Bijective (p.decode x y) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j eq
    exact p.distinct x y i j (congrArg Sigma.fst eq)
      (congrArg (fun q : Pair d e x y => q.2.1.val) eq)
  simp only [Pair,Fintype.card_fin,Fintype.card_sigma,Fintype.card_prod,p.count]

noncomputable def index : Index d e f :=
  fun x y => (Equiv.ofBijective _ (p.bijective x y)).symm

end Paths

/-- A collection of blocks with a common denominator and magnitude bound. -/
structure Blocks (d : Size) where
  raw : ∀ x y v z, Mat (d x y) (d v z)
  den : ℕ
  limit : ℕ
  pos : 0 < den
  same : ∀ x y v z, (raw x y v z).den = den
  bound : ∀ x y v z, (raw x y v z).data.limit ≤ limit

namespace Blocks
variable {d e f : Size} (A : Blocks d) (B : Blocks e)

theorem bounded (x y v z : Vertex) (a : Fin (d x y)) (b : Fin (d v z)) :
    ((A.raw x y v z).data.t a b 0).Bound A.limit := by
  intro i
  exact ((A.raw x y v z).data.bound a b 0 i).trans (Int.ofNat_le.mpr (A.bound x y v z))

variable (p : Paths d e f)

def append (x y v z : Vertex) : Mat (f x y) (f v z) where
  data := {
    t := fun a b _ =>
      let u := p.decode x y a
      let w := p.decode v z b
      ((A.raw x u.1 v w.1).data.t u.2.1 w.2.1 0).mul
        ((B.raw u.1 y w.1 z).data.t u.2.2 w.2.2 0)
    limit := 6 * A.limit * B.limit
    bound := fun _ _ _ => (A.bounded _ _ _ _ _ _).mul (B.bounded _ _ _ _ _ _) }
  den := A.den * B.den
  pos := Nat.mul_pos A.pos B.pos

theorem val_append (x y v z : Vertex) (a : Fin (f x y)) (b : Fin (f v z)) :
    (A.append B p x y v z).val a b =
      let u := p.decode x y a
      let w := p.decode v z b
      (A.raw x u.1 v w.1).val u.2.1 w.2.1 * (B.raw u.1 y w.1 z).val u.2.2 w.2.2 := by
  simp only [append,Mat.val,Matrix.of_apply,val_mul,Nat.cast_mul,A.same,B.same]
  ring

end Blocks

structure Table (d : Size) where
  D : Blocks d
  E : Blocks d

/-- Vertical edges, read from the first and fourth labels of the
connection records. -/
def neighbour : Vertex → ℕ :=
  ![2097152,247463936,6291456,8388608,100663296,25165824,33554432,16384,49152,1933312,327680,262144,655360,524288,384,768,1536,4096,3584,12800,512,5,6,42,32,82,18,2]

def edge (x v : Vertex) : Prop := (neighbour x >>> v.val) % 2 = 1

instance (x v : Vertex) : Decidable (edge x v) := by unfold edge; infer_instance

def origin : Fin 56 → Vertex :=
  ![0,1,1,1,1,1,2,2,3,4,4,5,5,6,7,8,8,9,9,9,9,9,10,10,11,12,12,13,14,14,15,15,16,16,17,18,18,18,19,19,19,20,21,21,22,22,23,23,23,24,25,25,25,26,26,27]

def dest : Fin 56 → Vertex :=
  ![21,22,23,25,26,27,21,22,23,25,26,23,24,25,14,14,15,15,16,18,19,20,16,18,18,17,19,19,7,8,8,9,9,10,12,9,10,11,9,12,13,9,0,2,1,2,1,3,5,5,1,4,6,1,4,1]

theorem edges : ∀ x v, edge x v → ∃ i, origin i = x ∧ dest i = v := by decide +kernel
theorem reverse : ∀ x v, edge x v → edge v x := by decide +kernel

namespace Blocks
variable {d : Size} (F : ∀ x y v z, Mat (d x y) (d v z)) (n : ℕ)

def Guard (p q : Fin 56) : Prop :=
  0 < d (origin p) (origin q) → 0 < d (dest p) (dest q) →
    (F (origin p) (origin q) (dest p) (dest q)).data.limit ≤ 2^n

instance (p q : Fin 56) : Decidable (Guard F n p q) := by unfold Guard; infer_instance

/-- Supply a common bound on each nonempty block of the vertical graph. -/
def onEdges (den : ℕ) (pos : 0 < den) (same : ∀ x y v z, (F x y v z).den = den)
    (guard : ∀ p q, Guard F n p q) : Blocks d where
  raw x y v z :=
    if edge x v ∧ edge y z ∧ 0 < d x y ∧ 0 < d v z then F x y v z
    else ⟨Block.zero,den,pos⟩
  den := den
  limit := 2^n
  pos := pos
  same x y v z := by split; exact same _ _ _ _; rfl
  bound x y v z := by
    split
    · next h =>
      obtain ⟨p,rfl,rfl⟩ := edges _ _ h.1
      obtain ⟨q,rfl,rfl⟩ := edges _ _ h.2.1
      exact guard p q h.2.2.1 h.2.2.2
    exact Nat.zero_le _

theorem onEdges_val {den : ℕ} {pos : 0 < den} {same : ∀ x y v z, (F x y v z).den = den}
    {guard : ∀ p q, Guard F n p q} {x y v z : Vertex} (xv : edge x v) (yz : edge y z) :
    ((onEdges F n den pos same guard).raw x y v z).val = (F x y v z).val := by
  ext i j
  simp only [onEdges,ite_eq_left (show edge x v ∧ edge y z ∧ 0 < d x y ∧ 0 < d v z from
    ⟨xv,yz,Nat.zero_lt_of_lt i.isLt,Nat.zero_lt_of_lt j.isLt⟩)]

end Blocks

/-- The input for one horizontal extension and projection. -/
structure Stage {d e m : Size} (A : Table d) (B : Table e) (T : Table m) where
  f : Size
  paths : Paths d e f
  I : ∀ x y, Mat (m x y) (f x y)
  J : ∀ x y, Mat (f x y) (m x y)

namespace Stage
variable {d e m : Size} {A : Table d} {B : Table e} {T : Table m} (S : Stage A B T)

def direct (x y v z : Vertex) := A.D.append B.D S.paths x y v z
def inverse (x y v z : Vertex) := A.E.append B.E S.paths v z x y

def Split (x y : Vertex) : Prop :=
  0 < m x y → Mat.inverse (S.I x y) (S.J x y)

instance (x y : Vertex) : Decidable (S.Split x y) := by unfold Split; infer_instance

def Local (x y v z : Vertex) : Prop :=
  (0 < m x y → 0 < S.f v z →
    Mat.pair (S.I x y) (S.direct x y v z) (T.D.raw x y v z) (S.I v z)) ∧
  (0 < S.f x y → 0 < m v z →
    Mat.pair (S.direct x y v z) (S.J v z) (S.J x y) (T.D.raw x y v z) ∧
    Mat.pair (S.I v z) (S.inverse x y v z) (T.E.raw v z x y) (S.I x y))

instance (x y v z : Vertex) : Decidable (S.Local x y v z) := by unfold Local; infer_instance

def Test (p q : Fin 56) := S.Local (origin p) (origin q) (dest p) (dest q)
instance (p q : Fin 56) : Decidable (S.Test p q) := by unfold Test; infer_instance

end Stage

end CatLib.MoritaClassification.Horizontal
