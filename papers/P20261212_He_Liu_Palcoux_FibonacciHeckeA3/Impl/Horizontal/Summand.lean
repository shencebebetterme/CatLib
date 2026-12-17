/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Connection.Root
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.Blocks

/-! # From block intertwining equations to categorical summands

A checked stage gives a horizontal crossing on the simple translation
at the chosen endpoint. All coefficients are those of the specified
compression, including the inverse crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Horizontal
open CategoryTheory Connection Flat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {d e m : Size} {A : Table d} {B : Table e} {T : Table m}

/-- The two blocks are extended by zero away from actual squares. -/
def Table.Supported (T : Table m) : Prop :=
  ∀ x y v z, ¬ (edge x v ∧ edge y z) →
    (T.D.raw x y v z).val = 0 ∧ (T.E.raw v z x y).val = 0

theorem Blocks.off {F : ∀ x y v z, Mat (d x y) (d v z)} {n den : ℕ}
    {pos : 0 < den} {same : ∀ x y v z, (F x y v z).den = den}
    {guard : ∀ p q, Guard F n p q} {x y v z : Vertex} (ne : ¬ (edge x v ∧ edge y z)) :
    ((onEdges F n den pos same guard).raw x y v z).val = 0 := by
  ext i j
  simp [onEdges,show ¬ (edge x v ∧ edge y z ∧ 0 < d x y ∧ 0 < d v z)
    from fun q => ne ⟨q.1,q.2.1⟩,Mat.val,Block.zero,AlgebraX5.Quad.scalar,
    AlgebraX5.Quad.val]

theorem Table.supported {D E : ∀ x y v z, Mat (d x y) (d v z)} {n m a b : ℕ}
    {pa : 0 < a} {pb : 0 < b}
    {sd : ∀ x y v z, (D x y v z).den = a} {se : ∀ x y v z, (E x y v z).den = b}
    {gd : ∀ p q, Blocks.Guard D n p q} {ge : ∀ p q, Blocks.Guard E m p q} :
    Table.Supported (m := d)
      ⟨Blocks.onEdges D n a pa sd gd,Blocks.onEdges E m b pb se ge⟩ :=
  fun _ _ _ _ ne => ⟨Blocks.off (same := sd) (guard := gd) ne, Blocks.off (same := se)
    (guard := ge) (fun h => ne ⟨reverse _ _ h.1,reverse _ _ h.2⟩)⟩

theorem building {P : Vertex → Prop} (r : P 0)
    (step : ∀ {x v}, edge x v → P x → P v) {x : Vertex} (hx : x < 7 ∨ 21 ≤ x) : P x := by
  have h21 : P 21 := step (by decide) r
  have h2 : P 2 := step (by decide) h21
  have h22 : P 22 := step (by decide) h2
  have h1 : P 1 := step (by decide) h22
  have h23 : P 23 := step (by decide) h1
  have h25 : P 25 := step (by decide) h1
  have h26 : P 26 := step (by decide) h1
  have h27 : P 27 := step (by decide) h1
  have h3 : P 3 := step (by decide) h23
  have h5 : P 5 := step (by decide) h23
  have h24 : P 24 := step (by decide) h5
  have h4 : P 4 := step (by decide) h25
  have h6 : P 6 := step (by decide) h25
  fin_cases x <;> first | assumption | exact False.elim (by revert hx; decide)

namespace Stage
variable (S : Stage A B T) (sp : ∀ x y, S.Split x y) (tests : ∀ p q, S.Test p q)

def factors (sp : ∀ x y, S.Split x y) : Factors ℂ S.f m where
  I x y := (S.I x y).val
  J x y := (S.J x y).val
  split x y := by
    ext a b
    rw [Mat.inverse.sound (sp x y (Nat.zero_lt_of_lt a.isLt))]

include tests in
theorem intertwine {x y v z : Vertex} (xv : edge x v) (yz : edge y z) :
    (S.I x y).val * (S.direct x y v z).val = (T.D.raw x y v z).val * (S.I v z).val ∧
    (S.direct x y v z).val * (S.J v z).val = (S.J x y).val * (T.D.raw x y v z).val ∧
    (S.I v z).val * (S.inverse x y v z).val = (T.E.raw v z x y).val * (S.I x y).val := by
  obtain ⟨p,rfl,rfl⟩ := edges _ _ xv
  obtain ⟨q,rfl,rfl⟩ := edges _ _ yz
  have h := tests p q
  refine ⟨?_,?_,?_⟩
  · ext i j
    rw [Mat.pair.sound (h.1 (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt j.isLt))]
  · ext i j
    rw [Mat.pair.sound (h.2 (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt j.isLt)).1]
  ext i j
  rw [Mat.pair.sound (h.2 (Nat.zero_lt_of_lt j.isLt) (Nat.zero_lt_of_lt i.isLt)).2]

end Stage

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Vertex → C} {X Y G Z : C ⥤ C} {h : Connection.Horizontal V X d}
    {l : Connection.Horizontal V Y e} {g : Vertical V G edge}
    {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G} {ζ : G ⋙ Z ≅ Z ⋙ G}

/-- Both orientations are given by the indicated blocks. -/
def Realizes (A : Table d) (c : Crossing ℂ h g χ) : Prop :=
  ∀ x y v z, Matrix.of (c.D x y v z) = (A.D.raw x y v z).val ∧
    Matrix.of (c.E x y v z) = (A.E.raw v z x y).val

theorem realizes_of_edges (support : A.Supported) (c : Crossing ℂ h g χ)
    (a : ∀ x y v z, edge x v → edge y z →
      Matrix.of (c.D x y v z) = (A.D.raw x y v z).val ∧
      Matrix.of (c.E x y v z) = (A.E.raw v z x y).val) : Realizes A c := by
  intro x y v z
  by_cases q : edge x v ∧ edge y z
  · exact a x y v z q.1 q.2
  rw [(support x y v z q).1,(support x y v z q).2]
  constructor <;> ext i j
  · exact c.d_zero _ _ _ _ q i j
  exact c.e_zero _ _ _ _ q i j

namespace Stage
variable (S : Stage A B T) (s : Basis ℂ V)
    {a : Crossing ℂ h g χ} {b : Crossing ℂ l g ψ}
    (ca : Realizes A a) (cb : Realizes B b) [Y.Additive] [Y.Linear ℂ]

include ca cb in
theorem block (x y v z : Vertex) :
    Matrix.of ((a.comp b s S.paths.index).D x y v z) = (S.direct x y v z).val ∧
    Matrix.of ((a.comp b s S.paths.index).E x y v z) = (S.inverse x y v z).val := by
  constructor
  · ext i j
    rw [direct,Blocks.val_append]
    simp only [← fun x y v z => (ca x y v z).1,← fun x y v z => (cb x y v z).1]
    rfl
  ext j i
  rw [inverse,Blocks.val_append]
  simp only [← fun x y v z => (ca x y v z).2,← fun x y v z => (cb x y v z).2]
  rfl

variable (sp : ∀ x y, S.Split x y) (tests : ∀ p q, S.Test p q)
    (source : ∀ x y, 0 < S.f x y → x < 7 ∨ 21 ≤ x)

include tests ca cb source in
theorem reaches : (S.factors sp).Reaches (a.comp b s S.paths.index) 0 := by
  intro x y i
  apply building Relation.ReflTransGen.refl _ (source x y (Nat.zero_lt_of_lt i.isLt))
  intro u v uv h
  refine h.tail ⟨uv, fun j k jk => ?_⟩
  rw [(S.block s ca cb u j v k).1]
  obtain ⟨left,right,_⟩ := S.intertwine tests uv jk
  simp only [Factors.P,factors]
  rw [Matrix.mul_assoc,left,← Matrix.mul_assoc,← Matrix.mul_assoc,right]

variable [X.Additive] [G.Additive] [G.Linear ℂ] (support : T.Supported)
    {w : Vertex} (single : ∀ y, m 0 y = if y = w then 1 else 0)
    (iso : Z.obj (V 0) ≅ V w) (lift : SplitsAt (V 0) (joinIso χ ψ) ζ)

include s sp tests ca cb source support single iso lift in
/-- The horizontal summand at the root endpoint has exactly the computed
crossing, with respect to a basis obtained from the two rectangular factors. -/
theorem summand :
    ∃ u : Connection.Horizontal V Z m, ∃ c : Crossing ℂ u g ζ, Realizes T c := by
  let f := S.factors sp
  let c := a.comp b s S.paths.index
  obtain ⟨r⟩ := f.cut_of_lift s c (S.reaches s ca cb sp tests source)
    single iso lift
  refine ⟨r.horizontal s,r.restrict s c,realizes_of_edges support _ ?_⟩
  intro x y v z xv yz
  obtain ⟨left,_,back⟩ := S.intertwine tests xv yz
  obtain ⟨p,q⟩ := S.block s ca cb x y v z
  have u (u w : Vertex) : (S.I u w).val * (S.J u w).val = 1 := f.split u w
  constructor
  · change (S.I x y).val * Matrix.of (c.D x y v z) * (S.J v z).val = _
    rw [show Matrix.of (c.D x y v z) = _ from p,left,Matrix.mul_assoc,u,Matrix.mul_one]
  change (S.I v z).val * Matrix.of (c.E x y v z) * (S.J x y).val = _
  rw [show Matrix.of (c.E x y v z) = _ from q,back,Matrix.mul_assoc,u,Matrix.mul_one]

end Stage

end CatLib.MoritaClassification.Horizontal
